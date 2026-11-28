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
Let $Sigma$ be a complete 2-sided stable minimal hypersurface in $RR^(n+1)$. WLOG assume $0 in Sigma$,
$|A(0)|=1$ and $|A|<=2$ by well-known reduction.

== Green's function
Let $0<=c<1$, $G=G_c$ be the minimal positive Green's function of $L_c=lap+c|A|^2$ on $Sigma$ with pole at 0,
normalized by $G~r^(2-n)$ when $r->0$. Let $b=G^(1/(2-n))$. We have $
  lap b^2&=2n abs(nd b)^2+(2c)/(n-2)|A|^2b^2, \ 
  t^(1-n)int_(b=t)abs(nd b)&=omega_(n-1)+c/(n-2) int_(b<t)abs(A)^2b^(2-n)dd(mu_Sigma)
. $ Let $alpha<0$, define $
  E^G_(c,alpha)&=int_(b>=1)|nd b|^4b^(alpha-n)dd(mu_Sigma), \
  E^A_(c,alpha)&=int_(b>=1)|A|^4b^(alpha-n+4)dd(mu_Sigma), \
  E_(c,alpha)&=E^G_(c,alpha)+E^A_(c,alpha)=int_(b>=1)(|nd log b|^4+|A|^4)b^(alpha-n+4)dd(mu_Sigma)
. $ If we write $
  rho=rho_(c,alpha)=(|A|^2b^2)/abs(nd b)^2, quad dd(mu_(c,alpha))=|nd b|^4b^(alpha-n)dd(mu_Sigma)
, $ then $
  E_(c,alpha)=int_(b>=1) (1+rho^2) dd(mu_(c,alpha))
. $ Let $
  hat(c)=c/(n-2), quad nu=(nd b)/abs(nd b), quad
  hat(Z)=Hess(b^2)/(2abs(nd b)^2)-g, quad hat(Z)_0=hat(Z)-(hat(c) rho)/n g, quad \
  hat(A)=A/abs(A), quad hat(nd A)=(b nd A)/(abs(nd b)abs(A)),
  quad hat(nd abs(A))=(b nd abs(A))/(abs(nd b)abs(A)) \
  cal(Q)(phi)=int_Sigma |nd phi|^2-|A|^2phi^2 dd(mu_Sigma), qquad 
  f_beta=rho^(beta\/4)abs(nd b)b^((alpha+2-n)/2)phi^(1/2)
. $ We define the following integrands: $
  I_1&=abs(hat(Z))^2-rho abs(hat(A)nu)^2+(alpha+n-2)hat(Z)(nu,nu)+hat(c)rho(3+2pari(hat(nd abs(A)),nu)), \
  I_3&=rho abs(hat(nd A))^2-rho^2+(alpha+4-n)rho pari(hat(nd abs(A)),nu), \
  I_2&=rho lr(pari(hat(A)^2,hat(Z))+(alpha+2-n)abs(hat(A)nu)^2-1/2(alpha+hat(c)rho)), \
  I_5&=rho lr(pari(hat(nd abs(A)),nu)+1/2(alpha+2+hat(c)rho)), qquad
  I_7=hat(Z)(nu,nu)+1/2(alpha+hat(c)rho), \
  I_4&=rho lr(abs(hat(nd A))^2-abs(hat(nd abs(A)))^2)-1/4 (alpha+4-n)^2rho, qquad
  I_6=rho-bigl(|hat(Z)nu+1/2(alpha+2-n)nu|)^2
. $ Then $int I_j phi dd(mu_alpha)=int R_j dd(mu_alpha)$ where $
  R_1&=-hat(Z)(nu,nu)b phi', qquad R_3=-rho pari(hat(nd abs(A)),nu)b phi', \
  R_2&=rho(1/2-abs(hat(A)nu)^2)b phi', qquad
  R_5=-1/2 rho b phi', qquad R_7=-1/2 b phi'
. $ And $int I_j phi dd(mu_alpha)=-cal(Q)(f_(6-j))+int R_j dd(mu_alpha)$ where $ 
  R_4&=rho lr(1/2 (alpha+4-n)b phi'+(b^2 phi'^2)/(4phi)), \
  R_6&=-1/2 (n-1+hat(c)rho)b phi'-1/2 b^2 phi''+(b^2 phi'^2)/(4phi)
. $ Note that by letting $phi->b phi'$ in $I_5,I_7$, we have $
  int_Sigma rho lr(pari(hat(nd abs(A)),nu)b phi'+1/2(alpha+3+hat(c)rho)b phi'+1/2 b^2 phi'')dd(mu_alpha)=0, \
  int_Sigma lr(hat(Z)(nu,nu)b phi'+1/2(alpha+1+hat(c)rho)b phi'+1/2 b^2 phi'')dd(mu_alpha)=0
. $ Let $
  tilde(alpha)=tilde(alpha)_(delta,p)(b):=alpha+b(log phi)'
. $ Write $tau=tilde(alpha)-alpha$, we have $
  b phi'=tau phi, quad b^2 phi''=lr(tau^2-tau+b tilde(alpha)')phi, quad (b^2 phi'^2)/phi=tau^2 phi
  . $ Let $tilde(I)_j$ be $I_j$ with $alpha$ replaced by $tilde(alpha)$. Then we have $ 
  int tilde(I)_j phi dd(mu_alpha)=0 quad (<=0 "for" j=4,6)
. $ for all $k$.

#lemma[
  There is a constant $C$ independent of $c$ such that $
    abs(nd log b)<=C, quad b>=1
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
    E^G_(0,alpha)<oo 
  . $ 
]
#proof[
  $
    E^G_(c,alpha)=int_1^oo lr(int_(b=t)abs(nd b)^3) t^(alpha-n)dd(t)
    <=C int_1^oo lr(t^(1-n)int_(b=t)abs(nd b)) t^(alpha+1)dd(t)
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
    L_c u=-(n-2)omega_(n-1)delta_0 quad  & "in" Omega_j,
    u=0 & "on" pt Omega_j
  ) $ Let $eta$ be a smooth cut-off supported on ${G_c<=1}$ and is 1 on ${G_c>=2}$, then $
    int_Sigma abs(nd (eta G^((j))))^2=int_Sigma (G^((j)))^2 abs(nd eta)^2-eta^2 G^((j))lap G^((j)) 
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
  If $E_(c,alpha)<oo$, then $
    int_(b>=1)abs(hat(Z))^2+rho abs(hat(nd A))^2 dd(mu_(alpha))<oo
  . $ 
]

#proof[
  Consider $
    K_1&=I_1-2hat(c)I_5-(n-2)I_7>=1/2abs(hat(Z))^2-C(1+rho^2), \ 
    K_2&=I_3-(alpha+4-n)I_5>=rho abs(nd A)^2-C(1+rho^2)
  . $ Let $eta_eps (b)$ be a family of smooth cut-off that is supported on $[1/2,2eps^(-1)]$, equals 1 on 
  $[1,eps^(-1)]$, and $
    0<=eta_eps<=1, qquad abs(b eta'_eps)+abs(b eta'_eps)^2/eta_eps<=C
  . $ The right hand side of $int K_i eta_eps dd(mu_alpha)$ are $
    int_Sigma lr(-hat(Z)(nu,nu)+hat(c)rho+(n-2)/2)b eta'_eps dd(mu_alpha), qquad
    int_Sigma rho lr(-pari(hat(nd abs(A)),nu)+(alpha+4-n)/2)b eta'_eps dd(mu_alpha)
  . $ By Young's inequality, the $Z$ and $nd abs(A)$ terms are absorbed by quadratic terms on the left.
  The rest terms are bounded by assumption. Let $eps->0$ we are done.
]

#lemma[
  If $E_(c,alpha_0)<oo$, $alpha_0<alpha_1$, let $K(c,alpha)$ be a constant coefficient linear combination 
  of $I_1~I_7$ and the coefficient of $I_4,I_6$ are non-negative, write $
    w=w_delta (b)=(1+delta b)^(alpha_0-alpha_1), qquad tau(b)=b(log w)'=(alpha_0-alpha_1) (delta b)/(1+delta b)
  . $ Then, $
    int_(b>=1)K(c,alpha_1+tau)w dd(mu_(alpha_1))<=C
  , $ where $C$ is independent of $delta$.
] <point-coercivity>
#proof[
  Let $eta_eps$ be the same cut-off as above, note that $alpha_1+tau in [alpha_0,alpha_1]$ and $
    w dd(mu_(alpha_1))<=delta^(alpha_0-alpha_1)dd(mu_(alpha_0))
  . $ Consider $int K(c,alpha_1+tau)w dd(mu_(alpha_1))$, the remainder terms on RHS are bounded by $
    lr(1+rho+bigl(|hat(Z)(nu,nu)|,s:#14pt)+rho bigl(|pari(hat(nd abs(A)),nu)|,s:#14pt))
    lr(abs(b eta'_eps)+abs(b eta'_eps)^2\/eta_eps)w dd(mu_(alpha_1))
  , $ which is integrable by assumption and the previous lemma. $eta'_eps$ is only non-zero on ${1/2<b<1}$
  and ${eps^(-1)<b<2eps^(-1)}$. On the inner ring the integral is bounded by $w<=1$, let $eps->0$ we see the
  integral on the outer ring vanishes. Note that $K(c,alpha_1+tau)$ is also integrable by assumption.
]

#lemma[
  For $n>=4$, $E^A_(c,alpha)<oo$ if and only if $E^G_(c,alpha)<oo$.
]
#proof[
  Let $
    K_1&=I_1-2hat(c)I_5-(n-2)I_7>=-alpha dot.c (n-1)/(4n)lr(alpha+(2n(n-2))/(n-1))-C(rho+rho^2), \ 
    K_3&=(n+2)I_4-I_3>=1/2 rho^2-2(alpha+4-n)^4
  . $ Apply @point-coercivity to $K_1$ and $K_3$ and let $delta->0$ we are done.
]

#lemma(name:"Interpolation")[
  For $n>=4$, if $E_(c_j,alpha_j)<oo$ for $j=0,1$, let $
    c_theta=(1-theta)c_0+theta c_1,qquad 1/(n-4-alpha_theta)=(1-theta)/(n-4-alpha_0)+theta/(n-4-alpha_1)
  , $ then $E_(c_theta,alpha_theta)<oo$.
] <interpolation>
#proof[
  Only need to prove $E^A_(c_theta,alpha_theta)<oo$. We have $
    E^A_(c_theta,alpha_theta)&=int_(b>=1)abs(A)^4 b_theta^(alpha_theta+4-n)dd(mu_Sigma)
    <=int_(b>=1)abs(A)^4 (b_0^(1-theta)b_1^theta)^(alpha_theta+4-n)dd(mu_Sigma) \
    &<=lr(int_(b>=1)|A|^4 b_0^(alpha_0+4-n))^((1-theta)(n-4-alpha_theta)/(n-4-alpha_0))
    lr(int_(b>=1)|A|^4 b_1^(alpha_1+4-n))^(theta (n-4-alpha_theta)/(n-4-alpha_1)) \
    &<oo
  . $ 
]

#ignore[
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
]

#lemma(name:"Improved Coercivity")[
  Suppose $Gamma:[0,1]->[0,1)times [-n,0)$ is a continuous path, and there is a universal $delta$, such that 
  for any $(c_0,alpha_0) in Gamma$ there is a linear combination such that $lambda_4,lambda_6>=0$, and for
  $c=c_0$, $0<=alpha-alpha_0<=delta$, $
    K=sum_(j=1)^7 lambda_j I_j>=C(1+rho^2). qquad "(Coercivity inequality)"
  $ Assume $E_(c,alpha)<oo$ at $Gamma(0)$, then $E_(c,alpha)<oo$ along $Gamma$.
]
#proof[
  For each $(c_0,alpha_0)in Gamma$. Apply @point-coercivity to $K$, we have $E_(c_0,alpha_0+delta_1)<oo$.
  Apply @interpolation to $(c_0,alpha_0+delta(alpha_0))$ and $(c,-n)$, we see that there is a neighborhood of
  $(c_0,alpha_0)$ that $E_(c,alpha)<oo$. Bootstrap from $Gamma(0)$ we are done by compactness.
]

#ignore[
#pagebreak()
$
  rho^(-beta\/2)J_1^((beta))&=
  abs(hat(Z))^2-rho abs(hat(A)nu)^2+beta lr(pari(hat(nd abs(A)),hat(Z)nu)-abs(hat(Z)nu)^2)
  +(alpha+beta+n-2)hat(Z)(nu,nu)+hat(c)rho(3+2pari(hat(nd abs(A)),nu)), \
  rho^(-beta\/2)J_3^((beta))&=
  abs(hat(nd A))^2-rho+(2-beta)lr(pari(hat(nd abs(A)),hat(Z)nu)-abs(hat(nd abs(A)))^2)
  +(alpha+beta+2-n)pari(hat(nd abs(A)),nu), \
  rho^(-beta\/2)J_(578)^((beta))&=beta pari(hat(nd abs(A)),nu)+(2-beta)hat(Z)(nu,nu)+alpha+beta+hat(c)rho \
  S_1^((beta))&=-rho^(beta\/2)hat(Z)(nu,nu)b phi', qquad
  S_3^((beta))=-rho^(beta\/2)pari(hat(nd abs(A)),nu)b phi', qquad
  S_(578)^((beta))=-rho^(beta\/2)b phi'
. $ 
]

#lemma[
  Let $c(t)=19/20 t$, $alpha(t)=-2+7/4 t$, $
    K=I_1-(4+5t)/25 I_2+(6t-5)/200 I_3+21/200 (I_4-I_5)+(1-t)/2 I_6+(21t-47)/10 I_7
  . $ Then for any $c=c(t)$, $0<=alpha-alpha(t)<=10^(-3)$, $
    K>=10^(-4)(1+rho^2)
  . $ Let $
    K'=23/100 I_3+1/10 I_4+I_5
  . $ Then for $c=c(1)$, $alpha=alpha(1)$, $
    K'>=10^(-3)(rho+rho^2)
  . $ 
]
