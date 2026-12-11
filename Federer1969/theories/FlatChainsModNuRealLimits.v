(** Federer (1969), 4.2.26, p. 427: elementary facts on limits used in
    "g_i(r) -> M^nu(S_r) as i -> oo" and in the application of 2.4.9
    "b g_i(b) - int_a^b g_i dL^1 -> b M^nu(T) - int_a^b M^nu(S_r) dL^1 r":
    eventual bounds in R-bar give real limits [nu_fine_eventual_limit];
    the limit of 2.3.2 of a real sequence in epsilon form
    [nu_order_limit_eps]; limits and [x, y] |-> b x - y [nu_eps_affine];
    the upper limit (2.3.2) at a point of convergence
    [nu_upper_limit_graph]; completeness of R [nu_real_cauchy_limit];
    uniqueness, sums, multiples and order of limits.  No currents. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype ereal lra ring.
From Federer Require Import RealMetricBackground PartialFunctionUP
  PartialFunctionLimitExtremaUP ExtendedRealOrderTopology
  ExtendedRealOrderLimit SummableRealFunctionUP RealErrorOrderLimit
  ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_fine_eventual_limit]: Federer 4.2.26, p. 427,
    "hence g_i(r) -> M^nu(S_r) as i -> oo": supporting lemma turning
    the eventual bounds y_i <= l + e and t < y_i (t < l) of a sequence
    in R-bar with finite limit l into the convergence of the real
    numbers fine y_i to l. *)
Lemma nu_fine_eventual_limit (R:realType) (y:nat->\bar R) (l:R):
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (y i<=l%:E+e%:E)%E)->
  (forall t,(t<l%:E)%E->exists N:nat,forall i,(N<=i)%N->(t<y i)%E)->
  forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->`|fine (y i)-l|<e.
Proof.
move=>hup hlow e he.
have he2:0<e/2 by rewrite divr_gt0.
have [N1 hN1]:=hup _ he2.
have hlt:((l-e/2)%:E<l%:E)%E by rewrite lte_fin; lra.
have [N2 hN2]:=hlow _ hlt.
exists (maxn N1 N2)=>i hi.
have:=hN1 i (leq_trans (leq_maxl _ _) hi).
have:=hN2 i (leq_trans (leq_maxr _ _) hi).
case:(y i)=>[x||] /=; rewrite -?EFinD.
- by rewrite lte_fin lee_fin ltr_norml=>h2 h1; apply/andP; split; lra.
- by rewrite leye_eq.
- by rewrite ltNge leNye.
Qed.

(** Source for [nu_order_limit_eps]: Federer 4.2.26, p. 427, the limit
    "-> b M^nu(T) - int_a^b M^nu(S_r) dL^1 r" of real numbers;
    supporting lemma: the limit of 2.3.2 of a real sequence with a real
    limit, in epsilon form. *)
Lemma nu_order_limit_eps (R:realType) (x:nat->R) (l:R):
  extended_order_limit (fun i=>(x i)%:E) l%:E->
  forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->`|x i-l|<e.
Proof.
move=>[hlo hhi] e he.
have hlt1:((l-e)%:E<l%:E)%E by rewrite lte_fin; lra.
have hlt2:(l%:E<(l+e)%:E)%E by rewrite lte_fin; lra.
have [N1 hN1]:=hlo _ hlt1.
have [N2 hN2]:=hhi _ hlt2.
exists (maxn N1 N2)=>i hi.
have:=hN1 i (leq_trans (leq_maxl _ _) hi).
have:=hN2 i (leq_trans (leq_maxr _ _) hi).
by rewrite !lte_fin ltr_norml=>h2 h1; apply/andP; split; lra.
Qed.

(** Source for [nu_eps_affine]: Federer 4.2.26, p. 427, the passage
    from "g_i(b) -> M^nu(T)" and "int_a^b g_i dL^1 -> int_a^b M^nu(S_r)
    dL^1 r" to the limit of b g_i(b) - int_a^b g_i dL^1.  Supporting
    lemma: limits of real sequences in epsilon form are compatible with
    [x_i, y_i] |-> b x_i - y_i. *)
Lemma nu_eps_affine (R:realType) (x y:nat->R) (lx ly b:R):
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->`|x i-lx|<e)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->`|y i-ly|<e)->
  forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    `|b*x i-y i-(b*lx-ly)|<e.
Proof.
move=>hx hy e he.
have hb0:=normr_ge0 b.
pose d:=e/(2*(`|b|+1)).
have hd:0<d by rewrite /d divr_gt0 //; lra.
have hbd:`|b|*d<=e/2.
  have h1:(`|b|+1)*d=e/2 by rewrite /d; field; lra.
  rewrite -h1 ler_wpM2r ?(ltW hd) //; lra.
have [N1 hN1]:=hx d hd.
have he2:0<e/2 by rewrite divr_gt0.
have [N2 hN2]:=hy _ he2.
exists (maxn N1 N2)=>i hi.
have h1:=hN1 i (leq_trans (leq_maxl _ _) hi).
have h2:=hN2 i (leq_trans (leq_maxr _ _) hi).
have h3:`|b*x i-y i-(b*lx-ly)|<=`|b|* `|x i-lx|+`|y i-ly|.
  have ->:b*x i-y i-(b*lx-ly)=b*(x i-lx)-(y i-ly) by ring.
  by rewrite -normrM ler_normB.
have h4:`|b|* `|x i-lx|<=`|b|*d by rewrite ler_wpM2l // ltW.
lra.
Qed.

(** Source for [nu_upper_limit_graph]: Federer 4.2.26, p. 427, the
    measurability of r |-> M^nu(S_r) needed for "and 2.4.9": supporting
    lemma: at a point where the real values f_i(x) converge to l, the
    upper limit (2.3.2, p. 74) of the f_i takes the value l. *)
Lemma nu_upper_limit_graph (R:realType) (X:Type) (f:nat->X->R)
    (g:partial_function X (extended_real_line R)) x (l:R):
  is_partial_function_upper_limit (fun i=>real_total_integrand (f i)) g->
  extended_order_limit (fun i=>(f i x)%:E) l%:E->
  partial_function_graph g x l%:E.
Proof.
move=>hg [hlo hhi].
have hgr i:partial_function_graph (real_total_integrand (f i)) x (f i x)%:E.
  exact/real_total_integrand_graph.
have [y hy]:partial_function_domain g x.
  rewrite (partial_function_upper_limit_domain hg).
  by exists 0%N=>i _; exists (f i x)%:E.
suff ->:l%:E=y by [].
apply/eqP; rewrite eq_le; apply/andP; split.
- apply:(partial_function_upper_limit_greatest hg hy)=>c [N hN].
  rewrite leNgt; apply/negP=>hc.
  have [N' hN']:=hlo c hc.
  have h1:=hN (maxn N N') (leq_maxl _ _) _ (hgr _).
  have:=hN' (maxn N N') (leq_maxr _ _).
  by rewrite ltNge h1.
- apply/lee_addgt0Pr=>e he.
  apply:(partial_function_upper_limit_lower hg hy).
  have hlt:(l%:E<(l+e)%:E)%E by rewrite lte_fin ltrDl.
  have [N hN]:=hhi _ hlt.
  exists N=>i hi z /real_total_integrand_graph <-.
  by rewrite -EFinD; exact:ltW (hN i hi).
Qed.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

(** Source for [nu_real_cauchy_limit]: Federer 4.2.26, p. 427, "it
    suffices to show that ... the sequence of numbers ||R_i||(u)
    converges"; supporting lemma (completeness of R): a real Cauchy
    sequence has a limit. *)
Lemma nu_real_cauchy_limit (R:realType) (x:nat->R):
  (forall e:R,0<e->exists N:nat,forall i j,(N<=i)%N->(N<=j)%N->
    `|x i-x j|<e)->
  exists l:R,lim_eps x l.
Proof.
move=>hx.
pose y i:=(x i:R^o).
have hc:cauchy (y @ \oo).
  apply/cauchyP=>e he; have [N hN]:=hx e he; exists (x N).
  suff : \forall k \near \oo, ball (y N) e (y k) by [].
  near=>k; rewrite /ball /= /y.
  have hk:(N<=k)%N by near:k; exact:nbhs_infty_ge.
  exact:hN (leqnn N) hk.
have hcv:cvgn y by apply:(cauchy_cvg _ hc); exact:_.
exists (lim (y @ \oo))=>e he.
have [N _ hN]:=(cvgrPdist_lt _ _).1 hcv e he.
by exists N=>i hi; rewrite distrC; exact:hN.
Unshelve. all: end_near.
Qed.

(** Source for [nu_eps_unique]: supporting lemma for "converges weakly
    (see 2.5.19) to a Daniell integral ||T||^nu", Federer 4.2.26,
    p. 427: real limits are unique. *)
Lemma nu_eps_unique (R:realType) (x:nat->R) (l l':R):
  lim_eps x l->lim_eps x l'->l=l'.
Proof.
move=>hl hl'.
have:=extended_order_limit_unique (real_error_extended_order_limit hl)
  (real_error_extended_order_limit hl').
by case.
Qed.

(** Source for [nu_eps_add]: supporting lemma for the additivity of the
    weak limit ||T||^nu, Federer 4.2.26, p. 427: limits of sums. *)
Lemma nu_eps_add (R:realType) (x y:nat->R) (lx ly:R):
  lim_eps x lx->lim_eps y ly->lim_eps (fun i=>x i+y i) (lx+ly).
Proof.
move=>hx hy e he.
have he2:0<e/2 by rewrite divr_gt0.
have [N1 hN1]:=hx _ he2; have [N2 hN2]:=hy _ he2.
exists (maxn N1 N2)=>i hi.
have:=hN1 i (leq_trans (leq_maxl _ _) hi).
have:=hN2 i (leq_trans (leq_maxr _ _) hi).
rewrite !ltr_norml=>/andP[h1 h2] /andP[h3 h4].
by apply/andP; split; lra.
Qed.

(** Source for [nu_eps_scale]: supporting lemma for the homogeneity of
    the weak limit ||T||^nu, Federer 4.2.26, p. 427. *)
Lemma nu_eps_scale (R:realType) (x:nat->R) (l c:R):
  lim_eps x l->lim_eps (fun i=>c*x i) (c * l).
Proof.
move=>hx e he.
have h0:lim_eps (fun _:nat=>0:R) 0 by move=>d hd; exists 0%N=>i _;
  rewrite subrr normr0.
have [N hN]:=nu_eps_affine c hx h0 he.
by exists N=>i hi; have:=hN i hi; rewrite !subr0.
Qed.

(** Source for [nu_eps_le]: supporting lemma for the monotonicity of
    the weak limit ||T||^nu, Federer 4.2.26, p. 427: limits preserve
    the order. *)
Lemma nu_eps_le (R:realType) (x y:nat->R) (lx ly:R):
  (forall i,x i<=y i)->lim_eps x lx->lim_eps y ly->lx<=ly.
Proof.
move=>hxy hx hy; rewrite leNgt; apply/negP=>hlt.
have he:0<(lx-ly)/2 by rewrite divr_gt0 // subr_gt0.
have [N1 hN1]:=hx _ he; have [N2 hN2]:=hy _ he.
have:=hN1 (maxn N1 N2) (leq_maxl _ _).
have:=hN2 (maxn N1 N2) (leq_maxr _ _).
have:=hxy (maxn N1 N2).
by rewrite !ltr_norml=>h /andP[h1 h2] /andP[h3 h4]; lra.
Qed.
