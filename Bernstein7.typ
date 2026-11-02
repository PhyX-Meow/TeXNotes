#import "@phyxmeow/preamble:1.0.0": *
#show: preamble.with(
  font: "concrete",
  heading-font: "miama",
  numbering: "1.1.",
)

#title(font:"miama")[
  Notes on Stable Bernstein
]

// #let kpa = math.kappa
// #let indent = h(0em) + v(0em, weak:true)
// #show math.equation: set math.lr(size:0pt)
// #show math.chevron.l: set text(size:14pt)
// #show math.chevron.r: set text(size:14pt)
// #let lr(body,s:100%+0pt) = math.lr($(body)$, size:s)
// #let bigl(body,s:100%+0pt) = math.lr(body, size:s)

== Setup
Let $Sigma$ be a 2-sided stable minimal hypersurface in $RR^(n+1)$. WLOG assume $0 in Sigma$, $|A(0)|=1$ and
$|A|<=2$ by well-known reduction.

== Green's function
Let $G$ be the minimal positive Green's function on $Sigma$ with pole at 0, normalized by $G^(RR^n)=r^(2-n)$.
Let $b=G^(1/(2-n))$. We have $
  lap b^2=2n abs(nd b)^2, quad quad r^(1-n)int_(b=r)abs(nd b)="Constant".
$ Define $
  F(r)=r^(1-n)int_(b=r)abs(nd b)^3, quad quad dd(mu_alpha)=abs(nd b)^4 b^(alpha-n)dd(V_Sigma)
. $ By co-area formula, for any good $f$, $
  int_Sigma f dd(mu_alpha)=int_0^oo lr(r^(1-n)int_(b=r)f abs(nd b)^3) r^(alpha-1)dd(r)
. $ The stability inequality is $
  int_Sigma abs(A)^2 phi^2<=int_(Sigma)abs(nd phi)^2
. $ SSY gives, for $(n-2)/n<=t<1+sqrt(2/n)$, $
  int_Sigma abs(A)^(2+2t) phi^(2+2t)<=C int_(Sigma)abs(nd phi)^(2+2t)
. $ We expect that $|A|^2~r^(-2)$ and $r~b\/abs(nd b)$, so let $rho=abs(A)^2 b^2/abs(nd b)^2$.
Note that for any vector $v$, $Ric^Sigma (v,v)=-abs(A v)^2$. Let $
  Z=Hess(b^2)-2 abs(nd b)^2 g, quad hat(Z)=Z/(2abs(nd b)^2), quad nu=(nd b)/abs(nd b), quad hat(A)=A/abs(A)
. $ By CM, $
  1/2 lap (abs(nd b)^2 b^(2-n))=1/4 b^(-n)lr(abs(Z)^2-abs(A(nd b^2))^2)
  =lr(abs(hat(Z))^2-rho abs(hat(A)nu)^2)abs(nd b)^4 b^(-n)
. $ Hence for $phi=phi(b)$, integrate $1/2 lap(abs(nd b)^2 b^(2-n))b^alpha phi$, we get $
  int lr(abs(hat(Z))^2-rho abs(hat(A)nu)^2)phi dd(mu_alpha)
  =int alpha/2(alpha+n-2)phi+(alpha+(n-1)/2)b phi'+1/2 b^2 phi'' dd(mu_alpha)
. $ Hence if let $
  I_1=abs(hat(Z))^2-rho abs(hat(A)nu)^2-alpha/2 (alpha+n-2)
, $ then $
  int I_1 phi dd(mu_alpha)=int (alpha+(n-1)/2)b phi'+1/2 b^2 phi'' dd(mu_alpha)
. $ Let $
  hat(nd A)=(b nd A)/(abs(nd b)abs(A)), quad hat(nd abs(A))=(b nd abs(A))/(abs(nd b)abs(A))
. $ Integrate $lap(abs(A)^2)b^(4-n+alpha)phi$ we get: Let $
  I_3=rho lr(abs(hat(nd A))^2-rho)-1/2 (alpha+2)(alpha+4-n)rho
, $ then $
  int I_3 phi dd(mu_alpha)=int lr((alpha+(7-n)/2)b phi'+1/2 b^2 phi'')rho dd(mu_alpha)
. $ Let $
  P=beta pari(hat(nd abs(A)),nu)+(alpha+beta+n-2)/2,quad Q=(2-beta)hat(Z)(nu,nu)+(alpha+beta-n+2)/2
. $  Integrate $div(rho^(beta\/2) b^(alpha-n+1)abs(nd b)^2 nd b)phi$, we get ($I_5,I_7,I_8$): #text(red)[$
  int lr(P+Q)phi dd(mu_alpha^beta)=-int b phi' dd(mu_alpha^beta)
, $] where $dd(mu_alpha^beta)=rho^(beta\/2)dd(mu_alpha)$. Let $beta=0,2$ respectively, we get $
  int lr(hat(Z)(nu,nu)+alpha/2) phi dd(mu_alpha)&=-1/2 int b phi' dd(mu_alpha) \
  int rho lr(pari(hat(nd abs(A)),nu)+alpha/2+1) phi dd(mu_alpha)&=-1/2int rho b phi' dd(mu_alpha)
. $ Let $
  J=(2-beta)lr(abs(hat(Z))^2-rho abs(hat(A)nu)^2)+beta lr(rho-abs(hat(nd A))^2)
  +beta(2-beta)lr(abs(hat(nd abs(A)))^2-abs(hat(Z)nu)^2)
. $ Then integrate $lap (abs(A)^(beta)abs(nd b)^(2-beta)b^(2-n))b^(alpha+beta)phi$, we get ($I_1,I_3$): $
  int (J-2(alpha+beta)P)phi dd(mu_alpha^beta)&=int (2P+(alpha+beta+1))b phi'+b^2 phi'' dd(mu_alpha^beta) \
  int (J+2(alpha+beta)Q)phi dd(mu_alpha^beta)&=-int (2Q+(alpha+beta+1))b phi'+b^2 phi'' dd(mu_alpha^beta)
. $ Combine with previous, we get #text(red)[$
  int (J+(alpha+beta)(Q-P))phi dd(mu_alpha^beta)&=-int (Q-P)b phi' dd(mu_alpha^beta)
. $] Next, integrate $div(b^(alpha+3-n)A^2(nd b))phi$ we get ($I_2$): $
  int rho lr(pari(hat(A)^2,hat(Z))+(alpha+2-n)abs(hat(A)nu)^2-alpha/2) phi dd(mu_alpha)
  =int rho lr(1/2-abs(hat(A)nu)^2) b phi' dd(mu_alpha)
. $ Then, in stability inequality, let $
  f_beta=rho^(beta\/4)abs(nd b)b^((2-n+alpha)/2)phi^(1/2)
. $ We get $
  1/2 cal(Q)(f_beta)=&-int lr(beta lr(abs(hat(nd A))^2-abs(hat(nd abs(A)))^2)+(2-beta)lr((rho-abs(hat(Z)nu)^2)
  +(abs(hat(Z))^2-rho abs(hat(A)nu)^2)))phi dd(mu_alpha^beta) \
  &+int 1/2 lr(lr(alpha+beta+(1-beta)(n-2))^2+beta(2-beta)(n-3)^2,s:#16pt)phi dd(mu_alpha^beta) \
  &-int beta(2-beta)/2 bigl(|hat(nd abs(A))-hat(Z)nu+nu|,s:#100%)^2 phi dd(mu_alpha^beta) \
  &+int (alpha+beta+(1-beta)(4-n))b phi'+(b^2 phi'^2)/(2phi) dd(mu_alpha^beta)
. $ When $beta=0,2$, let $
  I_6=rho-abs(hat(Z)nu)^2-((n-2)^2-alpha^2)/4,quad 
  I_4=rho lr(abs(hat(nd A))^2-abs(hat(nd abs(A)))^2)-(alpha+4-n)^2/4 rho
, $ we get $
  int I_6 phi dd(mu_alpha)&=-1/4 cal(Q)(f_0)
  -int 1/2 (alpha+1) b phi'-(b^2 phi'^2)/(4phi)+1/2 b^2 phi'' dd(mu_alpha) \
  int I_4 phi dd(mu_alpha)&=-1/4 cal(Q)(f_1)
  +int rho lr(1/2 (alpha+4-n)b phi'+(b^2 phi')^2/(4phi)) dd(mu_alpha)
. $

#lemma(name: "Coercivity")[
  For a non-negative $f in C^0 [1,oo)$, let $ 
    cal(M)_alpha (f)=int_1^oo f(r)r^(alpha-1)dd(r)
  . $ Suppose $cal(M)_(alpha_1)(f)<oo$ and for any $alpha in [alpha_1,alpha_2]$, and $phi in C_0^oo (1,oo)$, $
    int_1^oo f phi r^(alpha-1) dd(r)<=C int_1^oo f lr((r phi')^4+(r^2 phi'')^4)r^(alpha-1)dd(r)
  $ uniformly in $alpha$. Then $cal(M)_(alpha_2)(f)<oo$.
]

#pagebreak()
$
  I_3&=rho lr(abs(hat(nd A))^2-rho)-1/2 (alpha+2)(alpha+4-n)rho \
  I_4&=rho lr(abs(hat(nd A))^2-abs(hat(nd abs(A)))^2)-(alpha+4-n)^2/4 rho \
  I_6&=rho-abs(hat(Z)nu)^2-((n-2)^2-alpha^2)/4 \
  rho^(-1\/2)I_(4,6)
  &=abs(hat(nd A))^2-abs(hat(nd abs(A)))^2+rho-abs(hat(Z)nu)^2+abs(hat(Z))^2-rho abs(hat(A)nu)^2 \
  &#hide[=]+1/2 bigl(|hat(nd abs(A))-hat(Z)nu+nu|,s:#100%)^2-1/2(alpha+1)^2-1/2(n-3)^2 \
  I_1&=abs(hat(Z))^2-rho abs(hat(A)nu)^2-alpha/2 (alpha+n-2) \
  I_(5,7,8)&=rho^(beta\/2)lr(beta pari(hat(nd abs(A)),nu)+(2-beta)hat(Z)(nu,nu)+alpha+beta) \
  I_2&=rho lr(pari(hat(A)^2,hat(Z))+(alpha+2-n)abs(hat(A)nu)^2-alpha/2)
. $ 
