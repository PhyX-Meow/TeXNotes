#import "@phyxmeow/preamble:1.0.0": *
#show: preamble.with(
  font: "concrete",
  heading-font: "miama",
  numbering: "1.1.",
)

#title(font:"miama")[
  Notes on Stable Bernstein
]

== Setup
Let $Sigma$ be a 2-sided stable minimal hypersurface in $RR^(n+1)$. WLOG assume $0 in Sigma$, $|A(0)|=1$ and
$|A|<=2$ by well-known reduction.

== Green's function
Let $0<=c<1$, $G=G_c$ be the minimal positive Green's function of $L_c=lap+c|A|^2$ on $Sigma$ with pole at 0,
normalized by $G~r^(2-n)$ when $r->0$. Let $b=G^(1/(2-n))$. We have $
  lap b^2&=2n abs(nd b)^2+(2c)/(n-2)|A|^2b^2, \ 
  int_(b=t)abs(nd b)&=t^(n-1)/(n-2)lr(1+c int_(b<t)abs(A)^2b^(2-n)dd(mu_Sigma))
. $ Let $alpha<0$, define $
  P_(c,alpha)&=int_(b>=1)|nd b|^4b^(alpha-n)dd(mu_Sigma), \
  Q_(c,alpha)&=int_(b>=1)|A|^4b^(alpha-n+4)dd(mu_Sigma), \
  E_(c,alpha)&=int_(b>=1)(|nd log b|^4+|A|^4)b^(alpha-n+4)dd(mu_Sigma)=P_(c,alpha)+Q_(c,alpha)
. $ If we write $
  rho=rho_(c,alpha)=(|A|^2b^2)/abs(nd b)^2, quad dd(mu_(c,alpha))=|nd b|^4b^(alpha-n)dd(mu_Sigma)
, $ then $
  E_(c,alpha)=int_(b>=1) (1+rho^2) dd(mu_(c,alpha))
. $ 

#lemma[
  There is a constant $C$ independent of $c$ such that $
    abs(nd log b)<=C
  . $ 
]
#proof[
  Follows by gradient estimate of elliptic equations and the fact that $|A|<=2$, and $G$ is $C^1$-close to
  $r^(2-n)$ when $r->0$.
]
#lemma[
  Let $c_0<c_1$, $0<=theta<=1$, $c_theta=(1-theta)c_0+theta c_1$, then $
    G_(c_0)<=G_(c_1), qquad G_(c_theta)<=G_(c_0)^(1-theta)G_(c_1)^(theta)
  . $ 
]
#proof[
  Let $h_i=log G_(c_i)$, $H=exp((1-theta)h_0+theta h_1)$, then $
    (L_(c_theta)H)/H=-theta(1-theta)abs(nd h_0-nd h_1)^2<=0
  . $ The rest follows by comparison theorems.
]

#lemma[
 For any $alpha< -2$, $ 
    P_(0,alpha)<oo 
  . $ 
]
#proof[
  $
    P_(c,alpha)=int_1^oo lr(int_(b=t)abs(nd b)^3) t^(alpha-n)dd(t)
    <=int_1^oo lr(t^(1-n)int_(b=t)abs(nd b)) t^(alpha+1)dd(t)
  . $ When $c=0$, the inner bracket is constant. The claim follows from $alpha< -2$.
]

#lemma[
  For any $c<1$, $
    E_(c,-n)<oo
  . $
]
#proof[
  Let $0 in Omega_1 cc cc Omega_2 cc cc dots.c$ be a smooth 
  exhaustion of $Sigma$. $G_c^((j))$ be the unique positive solution of $
  cases(
    L_c u=-(n-2)omega_(n-1)delta_0 quad  & "in" B(0,j),
    u=0 & "on" pt B(0,j)
  ) $ Let $eta$ be a smooth cut-off supported on ${G_c<=1/2}$ and is 1 on ${G_c<=1}$, then $
    int_Sigma abs(nd (eta G^((j))))^2=int_Sigma (G^((j)))^2 abs(nd eta)^2-eta^2 lap G^((j)) 
    =int_Sigma (G^((j)))^2 abs(nd eta)^2+c|A|^2(eta G^((j)))^2
  . $ By stability, we have $
    int_Sigma abs(nd (eta G^((j))))^2>=int_Sigma |A|^2(eta G^((j)))^2
  . $ Hence $
    int_Sigma abs(nd (eta G^((j))))^2+|A|^2(eta G^((j)))^2<=2/(1-c)int_Sigma (G^((j)))^2 abs(nd eta)^2
  . $ Let $j->oo$, $G^((j))$ converges to $G_c$ monotone and smoothly. We see $
    int_(G<=1)abs(nd G)^2+|A|^2G^2<=2/(1-c)int_(1/2<=G<=1)G^2abs(nd eta)^2<oo
  . $ Hence $
    E_(c,-n)&=int_(b>=1)(abs(nd b)^4b^(-4)+|A|^4)b^(4-2n)
    <=C int_(b>=1)abs(nd b)^2b^(2-2n)+|A|^2b^(4-2n) \
    &<=C int_(G<=1)abs(nd G)^2+|A|^2G^2<oo
  . $ 
]

#lemma[
  $Q_(c,alpha)<oo$ if and only if $P_(c,alpha)<oo$.
]
#proof[
  By SSY, we have $
    int_Sigma |A|^4phi^4<=C int_Sigma abs(nd phi)^4
  . $ Let $phi=b^((alpha-n+4)\/4)$
]

#lemma(name: "Coercivity")[
  For a non-negative $f in C^0 [1,oo)$, let $ 
    cal(M)_alpha (f)=int_1^oo f(r)r^(alpha-1)dd(r)
  . $ Suppose $cal(M)_(alpha_1)(f)<oo$ and for any $alpha in [alpha_1,alpha_2]$, and $phi in C_0^oo (1,oo)$, $
    int_1^oo f phi^4 r^(alpha-1) dd(r)<=C int_1^oo f lr((r phi')^4+(r^2 phi'')^4)r^(alpha-1)dd(r)
  $ uniformly in $alpha$. Then $cal(M)_(alpha_2)(f)<oo$.
]
#proof[
  Let $r=e^(t)$, the condition is equivalent to $
    int_0^oo f phi^4 e^(alpha t) dd(t)<=C int_0^oo f lr((phi')^4+(phi'')^4) e^(alpha t)dd(t)
  . $ Let $psi$ be non-negative, bounded, supported on $(0,oo)$ and $
    psi(t)=1/(delta+e^(-h t)), quad t>=1
  , $ where $0<h<<1$. We have $
    psi'(t)<=h psi(t), quad psi''(t)<=h^2 psi(t)
  . $  Let $eta(t)$ be a smooth monotone cut-off that is 1 on $[0,1]$ and 0 on $[2,oo]$ and let
  $phi(t)=psi(t) eta(eps t)$, we get $
    int_0^oo f lr(psi eta(eps t))^4 e^(alpha t) dd(t)<=M+C' int_1^oo f dot.c
    lr(h psi eta(eps t)+eps psi abs(eta')(eps t)+eps^2 psi abs(eta'')(eps t),s:#14pt)^4 e^(alpha t) dd(t)
  . $ Assume $cal(M)_alpha (f)<oo$, let $eps->0$, note that $psi$ is bounded by $delta^(-1)$, we have $
    int_0^oo f psi^4 e^(alpha t) dd(t)<=M+C' h^4 int_1^oo f psi^4 e^(alpha t) dd(t)
  . $ For $h^4<=(C')^(-1)<(100C)^(-1)$ the second term on the right is absorbed by the left. Finally let
  $delta->0$ we get $cal(M)_(alpha+4h)(f)<oo$.
]

#lemma(name:"Improved Coercivity")[
  
]

#pagebreak()
Let $hat(c)&=c/(n-2)$, then $
  I_1&=abs(hat(Z))^2-rho abs(hat(A)nu)^2+(alpha+n-2)hat(Z)(nu,nu)+hat(c)rho(3+2pari(hat(nd abs(A)),nu)), \
  I_3&=rho abs(hat(nd A))^2-rho^2+(alpha+4-n)rho pari(hat(nd abs(A)),nu), \
  I_2&=rho lr(pari(hat(A)^2,hat(Z))+(alpha+2-n)abs(hat(A)nu)^2-alpha/2-(hat(c)rho)/2), \
  I_5&=rho lr(pari(hat(nd abs(A)),nu)+1/2(alpha+2+hat(c)rho)), qquad
  I_7=hat(Z)(nu,nu)+1/2(alpha+hat(c)rho), \
  I_4&=rho lr(abs(hat(nd A))^2-abs(hat(nd abs(A)))^2)-1/4 (alpha+4-n)^2rho, qquad
  I_6=rho-bigl(|hat(Z)nu+1/2(alpha+2-n)nu|)^2, \
  rho^(-beta\/2)J_1^((beta))&=
  abs(hat(Z))^2-rho abs(hat(A)nu)^2+beta lr(pari(hat(nd abs(A)),hat(Z)nu)-abs(hat(Z)nu)^2)
  +(alpha+beta+n-2)hat(Z)(nu,nu)+hat(c)rho(3+2pari(hat(nd abs(A)),nu)), \
  rho^(-beta\/2)J_3^((beta))&=
  abs(hat(nd A))^2-rho+(2-beta)lr(pari(hat(nd abs(A)),hat(Z)nu)-abs(hat(nd abs(A)))^2)
  +(alpha+beta+2-n)pari(hat(nd abs(A)),nu), \
  rho^(-beta\/2)J_(578)^((beta))&=beta pari(hat(nd abs(A)),nu)+(2-beta)hat(Z)(nu,nu)+alpha+beta+hat(c)rho
. $ And $int I_k phi dd(mu_alpha)$ equals $int R_k dd(mu_alpha)$ where $
  R_1&=1/2 lr((alpha+1+hat(c)rho)b phi'+b^2 phi''), qquad
  R_3=1/2 rho lr((alpha+3+hat(c)rho)b phi'+b^2 phi''), \
  R_2&=rho(1/2-abs(hat(A)nu)^2)b phi', qquad
  R_5=-1/2 rho b phi', qquad R_7=-1/2 b phi', \
  R_4&=rho lr(1/2 (alpha+4-n)b phi'+(b^2 phi'^2)/(4phi)), qquad
  R_6=-1/2 (n-1+hat(c)rho)b phi'-1/2 b^2 phi''+(b^2 phi'^2)/(4phi), \
  S_1^((beta))&=-rho^(beta\/2)hat(Z)(nu,nu)b phi', qquad
  S_3^((beta))=-rho^(beta\/2)pari(hat(nd abs(A)),nu)b phi', qquad
  S_(578)^((beta))=-rho^(beta\/2)b phi'
. $ Note that by letting $phi->b phi'$ in $J_(578)$, and take $beta=0,2$, we have $
  int_Sigma rho lr(pari(hat(nd abs(A)),nu)b phi'+1/2(alpha+3+hat(c)rho)b phi'+1/2 b^2 phi'')dd(mu_alpha)=0, \
  int_Sigma lr(hat(Z)(nu,nu)b phi'+1/2(alpha+1+hat(c)rho)b phi'+1/2 b^2 phi'')dd(mu_alpha)=0
. $ Let $
  tilde(alpha)=tilde(alpha)_(delta,p)(b):=alpha+b(log phi)'
. $ Write $tau=tilde(alpha)-alpha$, we have $
  b phi'=tau phi, quad b^2 phi''=lr(tau^2-tau+b tilde(alpha)')phi, quad (b^2 phi'^2)/phi=tau^2 phi
. $ Replace $alpha$ by $tilde(alpha)$ in all $I$'s and $J$'s, we have $int tilde(I)_k phi
dd(mu_alpha)(="or"<=)0$ for all $k$.

Take $phi=(1+delta b^p)^(-(alpha+n)/p)$, then $
  tilde(alpha)=alpha-(alpha+n)(delta b^p)/(1+delta b^p), quad 
  b tilde(alpha)'=-p(alpha+n)(delta b^p)/(1+delta b^p)^2
. $ 
