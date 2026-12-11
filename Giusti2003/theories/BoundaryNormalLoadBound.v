(** Giusti (2003), Theorem 10.3, p. 353, (10.12).
    Estimate the right-hand side of the normal equation by
    the load, the first gradient and the known tangential
    second partials. The coordinate counts are explicit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanCoordinateLoneBound InnerNorm InnerNormInequalities EuclideanHomInnerCharts
  EuclideanRankOneInner SphereIntegralParametric HilbertFormCompactness RealNormUP
  NormMetric InnerNormedTopology EllipticSystemForms EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness RadialHolderExtensionPolar
  MeasurableFunctionUP PartialExtendedOrderLoci.
From Giusti2003 Require Import BoundaryNormalEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalLoadBound.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation v := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R n.+1 k (e i) (v j)).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable A : S -> S_m H R^o 2.
Variable W : 'I_n.+1 -> 'I_n.+1 -> S -> Y.
Variable load : S -> Y.
Variable G : S -> H.
Variable DA : 'I_k -> ('I_n.+1 * 'I_n.+1 * 'I_k)%type -> S -> R.
Local Notation error j x := (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
  DA j (i,l,b) x * G x (e l) b).
Local Notation corrected := (fun x : S => [ffun j : 'I_k => load x j - error j x]).
Local Notation rhs := (@giusti_10_3_normal_equation_rhs R S n k A W corrected).
Local Notation d_count := (((n.+1*n.+1*k)%N)%:R : R).
Local Notation w_count := (((n*k+n*n.+1*k)%N)%:R : R).

Theorem giusti_10_3_normal_load_bound (M L f g w : R) x :
  0 <= M -> 0 <= L -> 0 <= f -> 0 <= g -> 0 <= w ->
  (norm (A x) <= M%:E)%E ->
  (forall j, `|load x j| <= f) ->
  (forall i j l b, `|DA j (i,l,b) x| <= L) ->
  (forall l b, `|G x (e l) b| <= g) ->
  (forall i l b, i <> ord0 \/ l <> ord0 -> `|W i l x b| <= w) ->
  NY (rhs x) <= k%:R*(f+d_count*(L*g)+w_count*(M*w)).
Proof.
move=> hM hL hf hg hw hA hF hD hG hW.
have hCoeff i j l b : `|elliptic_coefficient (A x) i j l b| <= M.
  have h := @elliptic_form_value_bound R H NH GH (A x) M hA (r1 i j) (r1 l b).
  by rewrite !rank_one_norm !coordinate_basis_inner_norm !mul1r !mulr1 in h.
have hTan s : lift ord0 s <> ord0.
  by move=> eS; move: (lift_eqF ord0 s); rewrite eS eqxx.
have hTerm i j l b : i <> ord0 \/ l <> ord0 ->
    `|elliptic_coefficient (A x) i j l b*W i l x b| <= M*w.
  move=> h; rewrite normrM.
  exact: (ler_pM (normr_ge0 _) (normr_ge0 _) (hCoeff i j l b) (hW i l b h)).
have hError j : `|error j x| <= d_count*(L*g).
  apply: le_trans (ler_norm_sum _ _ _) _.
  have hE i : `|(\sum_(l < n.+1) \sum_(b < k) DA j (i,l,b) x*G x (e l) b)| <=
      \sum_(l < n.+1) \sum_(b < k) L*g.
    apply: le_trans (ler_norm_sum _ _ _) _.
    apply: ler_sum=> l _; apply: le_trans (ler_norm_sum _ _ _) _.
    apply: ler_sum=> b _; rewrite normrM.
    exact: (ler_pM (normr_ge0 _) (normr_ge0 _) (hD i j l b) (hG l b)).
  apply: le_trans (_ : _ <= \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k) L*g) _; first by apply: ler_sum=> i _; exact: hE i.
  rewrite !sumr_const !card_ord -[L*g*+k*+n.+1*+n.+1]mulr_natl
    -[L*g*+k*+n.+1]mulr_natl -[L*g*+k]mulr_natl !natrM.
  suff -> : (n.+1)%:R*((n.+1)%:R*(k%:R*(L*g))) = (n.+1)%:R*(n.+1)%:R*k%:R*(L*g)
    by rewrite lexx.
  ring.
have hFirst j : `|(\sum_(l < n) \sum_(b < k)
    elliptic_coefficient (A x) ord0 j (lift ord0 l) b*W ord0 (lift ord0 l) x b)| <= (n*k)%:R*(M*w).
  apply: le_trans (ler_norm_sum _ _ _) _.
  have hE l : `|(\sum_(b < k) elliptic_coefficient (A x) ord0 j (lift ord0 l) b*W ord0 (lift ord0 l) x b)| <=
      \sum_(b < k) M*w.
    apply: le_trans (ler_norm_sum _ _ _) _.
    by apply: ler_sum=> b _; apply: hTerm; right.
  apply: le_trans (_ : _ <= \sum_(l < n) \sum_(b < k) M*w) _; first by apply: ler_sum=> l _; exact: hE l.
  rewrite !sumr_const !card_ord -[M*w*+k*+n]mulr_natl -[M*w*+k]mulr_natl natrM.
  by rewrite mulrA.
have hLater j : `|(\sum_(i < n) \sum_(l < n.+1) \sum_(b < k)
    elliptic_coefficient (A x) (lift ord0 i) j l b*W (lift ord0 i) l x b)| <= (n*n.+1*k)%:R*(M*w).
  apply: le_trans (ler_norm_sum _ _ _) _.
  have hE i : `|(\sum_(l < n.+1) \sum_(b < k)
      elliptic_coefficient (A x) (lift ord0 i) j l b*W (lift ord0 i) l x b)| <=
      \sum_(l < n.+1) \sum_(b < k) M*w.
    apply: le_trans (ler_norm_sum _ _ _) _.
    apply: ler_sum=> l _; apply: le_trans (ler_norm_sum _ _ _) _.
    by apply: ler_sum=> b _; apply: hTerm; left.
  apply: le_trans (_ : _ <= \sum_(i < n) \sum_(l < n.+1) \sum_(b < k) M*w) _; first by apply: ler_sum=> i _; exact: hE i.
  rewrite !sumr_const !card_ord -[M*w*+k*+n.+1*+n]mulr_natl
    -[M*w*+k*+n.+1]mulr_natl -[M*w*+k]mulr_natl !natrM.
  by rewrite !mulrA.
have hRhs j : `|rhs x j| <= f+d_count*(L*g)+w_count*(M*w).
  rewrite /giusti_10_3_normal_equation_rhs /corrected !ffunE.
  apply: le_trans (ler_normB _ _) _.
  have h1 := le_trans (ler_normB _ _) (lerD (hF j) (hError j)).
  have h2 := le_trans (ler_normD _ _) (lerD (hFirst j) (hLater j)).
  apply: le_trans (lerD h1 h2) _.
  by rewrite natrD mulrDl.
apply: le_trans (euclidean_coordinate_lone_bound (rhs x)) _.
have e : (\sum_(j < k) (f+d_count*(L*g)+w_count*(M*w))) =
    k%:R*(f+d_count*(L*g)+w_count*(M*w)).
  rewrite sumr_const card_ord.
  exact: esym (mulr_natl (f+d_count*(L*g)+w_count*(M*w)) k).
rewrite -e.
by apply: ler_sum=> j _; exact: hRhs j.
Qed.
End BoundaryNormalLoadBound.

Section BoundaryNormalLoadMoment.
Variables (R : realType) (S : choiceType) (k : nat).
Local Notation Y := (R_n R k).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Variable rhs : S -> Y.
Variables f g w : S -> R.
Local Notation I h a := (is_measure_integral mu (real_total_integrand h) a%:E).

Theorem giusti_10_3_normal_load_square_moment (C D a b c : R) :
  is_measure_measurable_function mu (real_total_integrand (fun x => (NY (rhs x))^+2)) ->
  measure_almost_everywhere mu [set x | NY (rhs x) <= k%:R*(f x+C*g x+D*w x)] ->
  I (fun x => (f x)^+2) a -> I (fun x => (g x)^+2) b -> I (fun x => (w x)^+2) c ->
  exists q, I (fun x => (NY (rhs x))^+2) q /\
    0 <= q <= 3*(k%:R)^+2*(a+C^+2*b+D^+2*c).
Proof.
move=> hMeas hBound hA hB hC.
pose h x := (NY (rhs x))^+2.
pose major x := 3*(k%:R)^+2*((f x)^+2+C^+2*(g x)^+2+D^+2*(w x)^+2).
have hM : I major (3*(k%:R)^+2*(a+C^+2*b+D^+2*c)).
  exact: (@real_total_integral_scale R S mu hm _ _ _
    (real_total_integral_add hm (real_total_integral_add hm hA (real_total_integral_scale hm _ hB))
      (real_total_integral_scale hm _ hC))).
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand h) (real_total_integrand major)).
  apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hBound)=> x hx.
  exists (h x)%:E,(major x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /h.
  have hN := inner_norm_nonnegative (@euclidean_inner_productP R k) (rhs x).
  change (is_true (NY (rhs x) <= k%:R*(f x+C*g x+D*w x))) in hx.
  have hR := le_trans hN hx.
  have hSq := hx; rewrite -(ler_sqr hN hR) in hSq.
  apply: le_trans hSq _.
  pose y := f x.
  pose z := C*g x.
  pose t := D*w x.
  have eL : (k%:R*(f x+C*g x+D*w x))^+2 = (k%:R)^+2*(y+z+t)^+2.
    by rewrite exprMn.
  have eR : major x = (k%:R)^+2*(3*(y^+2+z^+2+t^+2)).
    rewrite /major /y /z /t !exprMn; ring.
  rewrite eL eR.
  have hK : 0 <= (k%:R : R)^+2 by rewrite sqr_ge0.
  apply: (@ler_wpM2l R _ hK).
  have e : 3*(y^+2+z^+2+t^+2)-(y+z+t)^+2 =
    (y-z)^+2+(y-t)^+2+(z-t)^+2 by ring.
  by rewrite -subr_ge0 e !addr_ge0 ?sqr_ge0.
have [r [q [hr [hq hqr]]]] := @measurable_integral_comparison R S mu hm _ _
  hMeas hM.1 hDom (or_introl (ex_intro _ _ (conj hM (ltry _)))).
rewrite (measure_integral_unique hq hM) in hqr.
have hr0 := @total_integral_nonnegative R S mu h r hm (fun x => sqr_ge0 _) hr.
have hFin : r \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hqr (ltry _).
exists (fine r); rewrite fineK //.
split; first exact: hr.
apply/andP; split; [by rewrite -lee_fin fineK | by rewrite -lee_fin fineK].
Qed.
End BoundaryNormalLoadMoment.
