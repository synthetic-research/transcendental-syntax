"""ES2020 first-order three-star paths: fork, global MGU clash, positive controls.

Checks only the displayed finite source diagrams with independent source-variable
scopes. Not a general source-diagram enumerator, a Lean proof, or a theorem
about ES2022's distinct simple-link admissibility.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Term:
    head: str
    args: tuple['Term', ...] = ()
    var: bool = False
    def __str__(self):
        return self.head if not self.args else f"{self.head}({','.join(map(str,self.args))})"


def V(x): return Term(x,var=True)
def F(x,*args): return Term(x,args)


@dataclass(frozen=True)
class Ray:
    sign: str
    colour: str
    term: Term
    def __str__(self):
        return f'{self.sign}{self.colour}({self.term})' if self.sign else str(self.term)


def port(sign,colour,t): return Ray(sign,colour,t)
def n(t): return Ray('','',t if isinstance(t,Term) else F(t))


def deref(t,subs):
    while t.var and t.head in subs: t=subs[t.head]
    return t


def occurs(x,t,subs):
    t=deref(t,subs)
    return (t.var and t.head==x) or any(occurs(x,v,subs) for v in t.args)


def mgu(eqs):
    todo=list(eqs);subs={}
    while todo:
        a,b=map(lambda t:deref(t,subs),todo.pop())
        if a==b:continue
        if a.var:
            if occurs(a.head,b,subs):return None
            subs[a.head]=b
        elif b.var:
            if occurs(b.head,a,subs):return None
            subs[b.head]=a
        elif a.head!=b.head or len(a.args)!=len(b.args):return None
        else:todo.extend(zip(a.args,b.args))
    return subs


def substitute(t,s):
    t=deref(t,s)
    return t if t.var else F(t.head,*(substitute(v,s) for v in t.args))


def scope(raw):
    def rename(t,i):
        return V(f'{i}:{t.head}') if t.var else F(t.head,*(rename(a,i) for a in t.args))
    return tuple(tuple(Ray(r.sign,r.colour,rename(r.term,i)) for r in star)
                 for i,star in enumerate(raw))


def links(stars):
    return tuple((i,j,k,l) for i,left in enumerate(stars) for j,a in enumerate(left)
                 for k,right in enumerate(stars) if k>i for l,b in enumerate(right)
                 if a.sign and b.sign and a.sign!=b.sign and a.colour==b.colour
                 and mgu(((a.term,b.term),)) is not None)


def ray_injective(edges):
    slots=[(i,j) for i,j,k,l in edges]+[(k,l) for i,j,k,l in edges]
    return len(slots)==len(set(slots))


def residual(stars,edges):
    assert ray_injective(edges)
    subst=mgu([(stars[i][j].term,stars[k][l].term) for i,j,k,l in edges])
    if subst is None:return None  # incorrect diagram, globally inconsistent
    used={(i,j) for i,j,k,l in edges}|{(k,l) for i,j,k,l in edges}
    vertices={i for i,j,k,l in edges for i in (i,k)}
    return tuple(Ray(r.sign,r.colour,substitute(r.term,subst))
                 for i in sorted(vertices) for j,r in enumerate(stars[i])
                 if (i,j) not in used)


def pair_ex(raw):
    """Complete Ex for the displayed two-template fixtures with at most one link."""
    stars=scope(raw); es=links(stars)
    assert len(es)<=1
    if not es:return stars
    result=residual(stars,es)
    return (result,) if result else ()  # ES2020 rejects closed diagrams


def pretty(output):
    return tuple(sorted(tuple(sorted(map(str,star))) for star in output))


def path(a,b,shared):
    p=(n('u'),port('+','a',F(a)))
    q=(port('-','a',V('X')),n('v'),port('+','b',V('X' if shared else 'Y')))
    r=(port('-','b',F(b)),n('w'))
    ss=scope((p,q,r)); es=links(ss)
    assert len(es)==2 and ray_injective(es)
    direct=residual(ss,es)
    staged_left=pair_ex((pair_ex((p,q))[0],r))
    staged_right=pair_ex((p,pair_ex((q,r))[0]))
    if shared and a!=b:
        assert direct is None
        assert staged_left and staged_right
        assert pretty(staged_left)!=pretty(staged_right)
    else:
        assert tuple(map(str,direct))==('u','v','w')
        assert pretty(staged_left)==pretty(staged_right)==(('u','v','w'),)
    return shared and a!=b


def main():
    # A single variable-bearing ray has TWO distinct compatible partners.
    fork=scope(((n('u'),port('+','a',V('X'))),
                (port('-','a',F('0')),),(port('-','a',F('1')),)))
    edges=links(fork)
    assert len(edges)==2 and not ray_injective(edges)
    assert {(i,j) for i,j,k,l in edges}=={(0,1)}
    assert all(pretty((residual(fork,(e,)),))==(('u',),) for e in edges)
    print('FORK: two separately correct saturated one-edge diagrams; shared ray excludes full path')

    # Unique partner per ray BUT a shared scoped X induces the contradictory
    # simultaneous equations X=0 and X=1. Full path is saturated, incorrect.
    p=(n('u'),port('+','a',F('0')))
    q=(port('-','a',V('X')),n('v'),port('+','b',V('X')))
    r=(port('-','b',F('1')),n('w'))
    ss=scope((p,q,r));es=links(ss)
    assert len(es)==2 and ray_injective(es)
    assert mgu(((F('0'),V('X')),(V('X'),F('1')))) is None
    assert residual(ss,es) is None
    assert pretty(pair_ex((pair_ex((p,q))[0],r)))==(('+b(0)','u','v'),('-b(1)','w'))
    assert pretty(pair_ex((p,pair_ex((q,r))[0])))==(('+a(0)','u'),('-a(1)','v','w'))
    print('CLASH: direct Ex=empty; staged results differ in both residual port and output count')

    failures=sum(path(a,b,shared) for a,b,shared in product(('0','1'),('0','1'),(True,False)))
    assert failures==2
    print('PATH FAMILY: 8 source-shaped cases, 6 globally coherent and stage-equal, 2 incoherent and stage-different')
    print('PASS — independent first-order unification and source port checks; NOT Lean')

if __name__=='__main__':main()
