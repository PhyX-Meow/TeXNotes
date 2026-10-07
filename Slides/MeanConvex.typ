#import "@phyxmeow/preamble:1.0.0": *
#import "@preview/numbly:0.1.0": numbly
#show: preamble.with(
  font: "stix2",
  heading-font: "",
  numbering: none,
)

#import touying.themes.university: *

#show: university-theme.with(
  aspect-ratio: "4-3",
  config-info(
    title: [A Frankel type theorem in Euclidean and hyperbolic spaces],
    author: [Haotian Xue],
    date: datetime.today(),
    institution: [Stanford University],
  )
)
#set text(size:20pt)

#title-slide()

== Introduction
Beginning of the story: Halfspace theorem.
#theorem(name:"Hoffman-Meeks-1990")[\
  A properly embedded non-planer minimal surface in $RR^3$ is not contained in a halfspace.
]
As a corollary, we could prove that any mean-convex region in $RR^3$ with disconnected boundary,
is a slab between two planes.

However, direct generalization to $RR^4$ fails. In $RR^4$ a Catenoid is actually contained in a slab.
Moreover, one can modify the minimal surface equation to get a Catenoid-shaped surface with strictly 
positive curvature, pointing to _either_ direction.

#align(center)[[Picture]]

#pagebreak()
To make the claim true, we need to strengthen the condition.

In 1961, Frankel proved that there does not exist two disjoint closed minimal surface in a positively
curved space. 

In his 2019 survey, Gromov remarked that we might trade the background (interior) curvature condition 
with boundary curvature condition. In particular, he conjectured that
#proposition(name:"Gromov's conjecture")[
  For all $n$, suppose there is a mean convex domain in $RR^(n+1)$ with disconnected boundary, then 
  on each boundary component, the mean curvature is not separated away from 0.
]

#pause

We answer "yes" to this conjecture:
#theorem(name:"X.")[
  Let $Omega cc RR^(n+1)$ be a regular region with disconnected boundary, let $Sigma_1,Sigma_2$ be
  two of the boundary components, then $
    inf H_(Sigma_1)+inf H_(Sigma_2)<=0
  . $ 
]
#text(size:16pt)[
  #h(-2em)
  \*By _regular region_ we mean a connected smooth region with properly embedded boundary.
]

== Minimizing geodesic
*Idea of proof:* Follow the method by Frankel.

In his theorem, he calculates the second variation of the shortest geodesic between two minimal
surface, and get a contradiction with stability from the positive curvature condition.

Want to do similar thing, and mean curvature on boundary could be used in place of background 
curvature to contradict stability.

#pause #h(-2em)
*Problem:* For a non-compact region, the minimizing geodesic simply does not exist.

- When minimizing length, the candidate could escape to infinity.

#pause
*Solution:* Pick a new metric $tilde(g)=u^(-2) g_0$, make $u=u(r)->0$ on $pt B(0,R)$.

Under proper order assumption to $u$, there exists a minimizing geodesic $gamma$ between two boundary
pieces in $Omega sect B(0,R)$.

We expect $u$ is close to 1 when $R$ is large so that we don't lose too much geometry structure.

#pause #h(-2em)
*Final choice:* $u=(1-(r/R)^2)^2$. The outer square seems unreasonable but is important to make terms
finite in the main estimate.

== Main estimate
Let $p,q$ be the two end points of the minimizing geodesic $gamma$ on boundary pieces
$Sigma_1,Sigma_2$, the second variation formula for vector field $X$ is given by $
  0<=I(X,X)=tilde(T)(q)tilde(dot.c)tilde(nd)_X X-tilde(T)(p)tilde(dot.c)tilde(nd)_X X 
  +int_(gamma)abs((tilde(nd)_(tilde(T))X)^perp)^2_(tilde(g))-tilde(R)(X,tilde(T),tilde(T),X)
  dd(tilde(s))
. $ Where $T,tilde(T)$ is the unit tangent of $gamma$ under $g,tilde(g)$.

#pause
We can choose $X$ be parallel vector field and let $X(p)$ vary in $T_p Sigma_1$. Then after taking
trace, $tilde(nd)_X X$ term will become mean curvature. Let $nu_j$ be inner normal of $Omega$
on $Sigma_j$, we get (after some simplification): $
  0<=-u(p)H_1 dot.c nu_1 (p)-u(q)H_2 dot.c nu_2 (q)+int_gamma n abs(u_T)^2-(lap u-u_(T T))dd(tilde(s))
. $ 

#pause
Under the previous choice of $u$, this could be estimate by $
  0<=-u(p)H_1 dot.c nu_1 (p)-u(q)H_2 dot.c nu_2 (q)+16n R^(-2)int_gamma u dd(tilde(s))
. $ 

#pause
*Problem:* The value of $u(p),u(q)$ could be very close to 0 then this gives nothing.

#pagebreak()

#align(center)[#rect[$
  0<=-u(p)H_1 dot.c nu_1 (p)-u(q)H_2 dot.c nu_2 (q)+16n R^(-2)int_gamma u dd(tilde(s))
. $]]
*Observation:* Although $u$ could be small, it does not change a lot along $gamma$.
#lemma[
  Along $gamma$, $u(dot.c)/u(p)=1+O(R^(-1))$.
]

#pause
To prove the lemma, we need the following facts:

- $abs(nd_(tilde(T))log u)=abs(nd_T u)=O(R^(-1))$ uniformly.

#pause
- By the minimalily of $gamma$, $tilde(L)(gamma)<=tilde(L)(gamma_0)$ for any fixed $gamma_0$
  connecting the surfaces.

#pause
- $tilde(L)(gamma_0)approx L(gamma_0)=O(1)$ for $R$ sufficiently large since $u->1$ on compact set.

#pause
Integrate $nd_(tilde(T))log u$ along $gamma$ we are done.

Then we can divide the above inequality by $u(p)$ to get $
  0<=-H_1(p)-H_2(q)(1+O(R^(-1)))+16n R^(-2)(1+O(R^(-1)))underbrace(tilde(L)(gamma),O(1))
. $ Let $R->oo$, we see $
  inf H_1+inf H_2<=H_1(p)+H_2(q)<=0
. $ 

== Decaying estimate
However, we can't rule out the fact that:

Two surfaces could have negative curvature at some point as the infimum, then the theorem does not
tell anything about the curvature far away.

#pause
To push the results further, we prove 
#theorem(name:"X.")[
  Let $Omega cc RR^(n+1)$ be a regular region with boundary components $Sigma_1,Sigma_2$. Assume 
  they are non-compact. Let $A_R={R\/3<abs(x)<R}$, then for $R$ sufficiently large, $
    inf_(A_R)H_1+inf_(A_R)H_2<=40n R^(-1)
    . $ If in addition assume $inf H_1+inf H_2=0$, then there is a constant $C'$ that for $R$
    sufficiently large, $
    inf_(A_R)H_1+inf_(A_R)H_2<=C' R^(-2)
  . $ 
]

- By this theorem we see, outside any compact region, the infimum still sum to 0.

#pagebreak()
The $R^(-1)$ and $R^(-2)$ in the decaying estimate is optimal in power,
#example[
  In $RR^2$, $Sigma_1={y=0}$, $Sigma_2~{y=abs(x)\/log abs(x)}$, then $
    H_2~r^(-1)(log r)^(-2)
  . $ 
]
#example[
  In $RR^4$, $f(t)=e^(1/(1-t))$ for $1/2<=abs(t)<1$, let $Sigma_1={x_0=1}$ and $Sigma_2$ be the 
  surface of revolution by $f$. Finally add a spherical cap to the hole. Then $
    H_2~r^(-2)(log r)^(-2)
  . $ 
]

#align(center)[[Picture]#h(30%) [Picture]]

#pagebreak()
If carefully evaluate the constants in the previous estimate, we get
#theorem(name:"Main estimate")[\
  Assume $H_j>=c_j$, $0 in gamma_0$ and $L_0:=L(gamma_0)<=R\/4$, then for $j=1,2$, $
    c_1+c_2<=5/2 L_0 R^(-1)abs(c_j)+30n L_0 R^(-2)
  . $ 
] The idea is to find a _good_ ball to apply this estimate.

#pause #h(-2em)
*Fact:* If hypersurface $S$ lies (locally) on one side of a ball $B_R$, and they touch at $p$,
then $H_S (p)<=H_(B_R)=n/R$ (with inward unit normal).

#pause
Write $c_j=inf_(A_R)H_j$. Assume in the contrary $c_1+c_2>=40n R^(-1)$ in $A_R$. Wlog assume
$c_1>=20n R^(-1)$. Under the principle of above fact, the mean convex side of $Sigma_1$ cannot hold
a very large ball, so there should exists a point $y_0$ on $Sigma_2$ that is close to $Sigma_1$.

#pause
To find such a point, pick any point $y_0$ on $Sigma_2$ with $abs(y_0)=2R\/3$. $y_0$ exists by the 
non-compactness of $Sigma_2$. Imagine a growing ball centered at $y_0$,
#pause
- If it touches $Sigma_1$ before it goes out of $A_R$, we are happy to apply the fact to see the 
  radius of this ball is no more than $n c_2^(-1)<=R\/20$.
#pause
- If not, rotate $B(y_0,R\/10)$ around 0 until it hits $Sigma_1$, this gives a contradiction
  because the ball is too large.

#pagebreak()
So there is a point $x_0 in Sigma_1$ with $
  |x_0-y_0|<=n c_1^(-1) 
. $ Draw a straight line from $y_0$ to $x_0$ and cut off the parts outside $Omega$, we get a line
$gamma_0$ connecting $x_0$ and some $y_1$ with $
  L(gamma_0)<=n c_1^(-1), quad quad B(x_0,R\/4)cc A_R 
. $

#pause
Apply main estimate to this $B(x_0,R\/4)$, we will get $
  40n R^(-1)<=c_1+c_2<=10L_0 R^(-1) abs(c_1)+480n L_0 R^(-2)
. $ Using $L_0<=n c_1^(-1)<=R\/20$, we get a contradiction.

#pause
When mean convex, $c_1,c_2>=0$. Previous estimate gives $c_1<=40n R^(-1)$.

#pause
By maximum principle, the distance between $Sigma_j sect B(0,R)$ is obtained on the boundary.
Hence there exists $y_0 in Sigma_2$, $abs(y_0)=2R\/3$ and a constant $K$ such that $d(y_0,Sigma_1)
<=K$. By same way we obtain a $gamma_0$ with $L(gamma_0)<=K$, $B(x_0,R\/4)cc A_R$.

#pause
Apply main estimate to that ball, we get $
  c_1+c_2<=10K R^(-1)c_1+480n K R^(-2)<=880n K R^(-2)
. $

== Generalization
Similar results could be obtained for hyperbolic spaces. But the decaying estimate is worse due to 
a bad term in second variation.
#theorem(name:"X.")[
  Let $(M^(n+1),g)$ be the hyperbolic space of constant curvature $-1$, $Omega
  cc M$ be a regular region with at least two boundary components $Sigma_1,
  Sigma_2$, then $
    inf H_1+inf H_2<=2n tanh(1/2 d(Sigma_1,Sigma_2))<2n
  . $ 
]
#remark[
  The "$<=$" here is sharp.
]
#theorem(name:"X.")[
  In the same setting, suppose $Sigma_j$'s are non-compact, let $A_R={R\/3<
  abs(x)<R}$, then for sufficiently large $R$, $
    inf_(A_R) H_1+inf_(A_R)H_2<=2n+13n R^(-2/3)
  . $ 
]
#remark[
  The $2n$ here is sharp.
]

== Fun problem
#proposition[
  If $Omega$ is a mean-convex regular region in $RR^(n+1)$ with disconnected boundary, then any of
  its boundary components is non-compact.
]

#h(-2em)
*Hint:* A complete properly embedded hypersurface divides $RR^(n+1)$ into exactly 2 components.

#v(25%)
#align(center)[#text(size:36pt)[
  *Thank you for listening!*
]]
