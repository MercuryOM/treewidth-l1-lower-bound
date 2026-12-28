"""Python 3.10+, NetworkX. Only stdout. Independent finite tests for M1."""
import json
from itertools import combinations, product
from fractions import Fraction
import networkx as nx

def strip(F, h, N):
    H=max(h.values())
    M=2*N
    G=nx.Graph()
    for a,b in F.edges:
        if h[a]>h[b]:
            a,b=b,a
        assert h[a]+1==h[b]
        for i in range(M):
            u,v=(a,b) if i%2==h[a]%2 else (b,a)
            G.add_edge((u,i),(v,i+1),length=1)
    for x in F:
        if h[x]%2==0:
            G.add_edge("u",(x,0),length=H)
            G.add_edge("v",(x,M),length=H)
    return G

def makebags(F, h, N, custom):
    M=2*N
    layer=[{(x,i) for x in F if h[x]%2==i%2} for i in range(M+1)]
    G=strip(F,h,N)
    B=nx.Graph()
    def attach(name,vs,parent=None):
        B.add_node(name,bag=vs)
        if parent is not None:
            B.add_edge(parent,name)
    attach("old",{"u","v"})
    attach(M,{"u","v"} | layer[M],"old")
    step=2 if custom else 1
    for i in range(M-step,-1,-step):
        attach(i,{"u"}|layer[i]|layer[i+step],i+step)
        if custom:
            for z in layer[i+1]:
                attach(z,{z}|set(G[z]),i)
    assert nx.is_tree(B)
    for v in G:
        assert nx.is_connected(B.subgraph([x for x in B if v in B.nodes[x]["bag"]]))
    for v,w in G.edges:
        assert any({v,w}<=B.nodes[x]["bag"] for x in B)
    width=max(len(b)-1 for b in nx.get_node_attributes(B,"bag").values())
    assert width <= (2*len(layer[0]) if custom else len(F))
    return width

def check(F,h,N,custom=False):
    H=max(h.values())
    diam=nx.diameter(F)
    assert N>diam>=H
    M=2*N
    G=strip(F,h,N)
    width=makebags(F,h,N,custom)
    D=dict(nx.all_pairs_dijkstra_path_length(G,weight="length"))
    assert D["u"]["v"]==M+2*H
    probes=[]
    for a,b in combinations(F,2):
        if h[a]==h[b]:
            ticks=[t for t in range(diam,M-diam+1) if (t-h[a])%2==0]
            assert len(ticks)>=N-diam
            for t in ticks:
                assert D[(a,t)][(b,t)]==nx.shortest_path_length(F,a,b)
            probes.append((a,b,ticks))
    arcs=[(a,b) if h[a]<h[b] else (b,a) for a,b in F.edges]
    V=[v for v in G if isinstance(v,tuple)]
    positions={v:i for i,v in enumerate(V)}
    constraints=[(positions[(a,t)],positions[(b,t+step)])
        for a,b in arcs for t in range(h[a]%2,M+1,2) for step in (1,-1)
        if 0<=t+step<=M]
    counts=[0,0,0]
    order=sorted(range(len(V)),key=lambda i:h[V[i][0]])
    predecessors={i:[x for x,y in constraints if y==i] for i in order}
    bits=[0]*len(V)
    badedge=0
    def enumerate_upsets(j):
        nonlocal badedge
        if j==len(order):
            yield bits
            return
        i=order[j]
        if any(bits[x] for x in predecessors[i]):
            badedge+=2**(len(V)-j-1)
        else:
            bits[i]=0
            yield from enumerate_upsets(j+1)
        bits[i]=1
        yield from enumerate_upsets(j+1)
    for bits in enumerate_upsets(0):
        z=dict(zip(V,bits))
        for u,v in product((0,1),repeat=2):
            sign=1 if v<=u else -1
            levels=range(0,M-H+1,2) if sign==1 else range(H+H%2,M+1,2)
            cuts=[{a:z[(a,j+sign*h[a])] for a in F} for j in levels]
            for a,b in arcs:
                A=sum(z[(b,t+1)]-z[(a,t)] for t in range(h[a]%2,M,2))
                C=sum(z[(b,t-1)]-z[(a,t)] for t in range(2-h[a]%2,M+1,2))
                w=a if h[a]%2==0 else b
                assert A-C==z[(w,M)]-z[(w,0)]
                P=A if sign==1 else C
                assert 2*P<=A+C-abs(v-u)+abs(z[(w,M)]-v)+abs(z[(w,0)]-u)
                assert all(f[a]<=f[b] for f in cuts)
                assert sum(f[b]-f[a] for f in cuts)<=P
                counts[1]+=1
            for a,b,ticks in probes:
                assert sum(f[b]!=f[a] for f in cuts)>=sum(z[(a,t)]!=z[(b,t)] for t in ticks)
                counts[2]+=1
            counts[0]+=1
    assert counts[0]+4*badedge==2**len(G)
    return dict(V=len(G),E=G.size(),width=width,raw=2**len(G),upsets_with_caps=counts[0],
                edge_tests=counts[1],pair_tests=counts[2])

def chain(m):
    layers=[[0]]+[[2*i-1,2*i] for i in range(1,m)]+[[2*m-1]]
    h={x:i%2 for i,layer in enumerate(layers) for x in layer}
    F=nx.Graph()
    for L,R in zip(layers,layers[1:]):
        F.add_edges_from(product(L,R))
    n=0
    for x in product((0,1),repeat=2*m):
        if any(x[u]>x[v] for u,v in F.edges if h[u]==0) or any(
            x[v]>x[u] for u,v in F.edges if h[v]==0):
            continue
        s=sum((2*h[L[0]]-1)*(sum(x[i] for i in L)*2//len(L)
             -sum(x[i] for i in R)*2//len(R)) for L,R in zip(layers,layers[1:]))
        d=(x[0]!=x[-1])+sum(x[L[0]]!=x[L[1]] for L in layers[1:-1])
        assert 2*d<=s
        n+=1
    c=Fraction(m,3*m-2)
    cuts=[({x} if h[x] else set(F)-{x},c) for x in F]
    for i in range(m):
        S=set().union(*layers[:i+1])
        cuts.append((S if i%2 else set(F)-S,1-2*c))
    for x,y in combinations(F,2):
        d=sum(w for S,w in cuts if (x in S)!=(y in S))
        assert d>=c*nx.shortest_path_length(F,x,y)
        if F.has_edge(x,y):
            assert d==1 and all(((x in S)-(y in S))*(h[x]-h[y])>=0 for S,w in cuts)
    assert h[0]==h[2*m-1]
    return dict(m=m,V=len(F),upsets=n,B=str(1/c))

def check_caps():
    # All cut orientations at two distinct old edges. Compare the symmetrized
    # distance of Bernoulli labels with ordinary independent rounding.
    checks=0
    for a,b,c,d in product((0,1),repeat=4):
        for L in (4,7,12):
            for s,t in product(range(1,L),repeat=2):
                f,g=min(s,L-s),min(t,L-t)
                p=(L-s)*a+s*b
                q=(L-t)*c+t*d
                x=f*abs(a-b)
                y=g*abs(c-d)
                sep=lambda i,j:L*(i+j)-2*i*j
                assert 0<=p+x<=L and 0<=q+y<=L
                assert sep(p+x,q+y)+sep(L-p+x,L-q+y)==2*sep(p,q)-4*x*y
                checks+=1
    return checks

def short():
    # Collapsed ends in the alternative proof (S), triangle as auxiliary graph.
    W=nx.complete_graph(3)
    N=3
    G=nx.Graph()
    low=lambda i,x: "u" if i==0 else ("v" if i==N else (i,x))
    centers=[]
    for i in range(N):
        for a,b in W.edges:
            z=(i,a,b)
            centers.append(z)
            G.add_edges_from((z,low(j,x)) for j in (i,i+1) for x in (a,b))
    D=dict(nx.all_pairs_shortest_path_length(G))
    assert D["u"]["v"]==2*N
    for i in range(1,N):
        for a,b in W.edges:
            assert D[low(i,a)][low(i,b)]==2
    ordinary=[x for x in G if x not in centers]
    n=0
    for raw in product((0,1),repeat=len(ordinary)):
        f=dict(zip(ordinary,raw))
        free=[z for z in centers if not any(f[x] for x in G[z])]
        f.update({z:1 for z in centers})
        for bits in product((0,1),repeat=len(free)):
            f.update(zip(free,bits))
            n+=1
            for a,b in W.edges:
                cost=sum(4*f[i,a,b]-sum(f[low(j,x)] for x in (a,b) for j in (i,i+1))
                         for i in range(N))
                term=abs(f["u"]-f["v"])+sum(abs(f[i,a]-f[i,b]) for i in range(1,N))
                assert 2*term<=cost
    return dict(V=len(G),E=G.size(),upsets=n,tests=n*W.size())

def main():
    C=nx.cycle_graph(4)
    X=nx.path_graph(3)
    Z=nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)])
    runs=[check(C,{0:0,1:1,2:2,3:1},3),
          check(X,{0:0,1:1,2:0},4,True),
          check(Z,{0:0,1:1,2:2,3:3,4:2,5:1},4)]
    ratio=Fraction(2700,2**17)
    assert ratio/(1-ratio)<1
    print(json.dumps(dict(short=short(),strips=runs,chains=[chain(m) for m in (4,6,8)],
                          geometric_union=str(ratio/(1-ratio)),symmetric_lift=check_caps()),
                     indent=2))
if __name__=="__main__":
    main()
