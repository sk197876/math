(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    The coercivity estimate after freezing the coefficients passes from
    the smooth cutoff tests to the weak cutoff gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness Bilinear SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticPartialEnergy
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureLpNormUP MeasureLpNorm
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderLimit RealScalarOrderLimits
  RealErrorOrderLimit JensenLimitTopology.
From Giusti2003 Require Import BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFrozenWeakEnergy.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation hN := (inner_norm_real_norm hDot).
Local Notation V := (inner_metric_space hDot).
Local Notation W := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : X -> S_m H R^o 2.
Variable M : R.
Hypotheses (hM : 0 < M) (hCoeff : forall x,
  (symmetric_operator_norm hN.1 (fun z : R^o => (`|z|)%R) (A x) <= M%:E)%E).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Pw f := (partial_function_total (f : X -> W)).
Local Notation Pv f := (partial_function_total (f : X -> V)).
Local Notation Meas f := (is_measure_measurable_function mu (Pw f)).
Local Notation L2 f := (measure_lp_norm mu N 2 (Pw f)).
Local Notation pair f g := (fun x => elliptic_form_value (A x) (f x) (g x)).
Local Notation E f g := (elliptic_partial_energy_integrand A (Pw f) (Pw g)).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) (a%:E)).

Local Lemma giusti_10_1_mixed_quadratic_bound (f g : X -> H) s t :
  Meas f -> Meas g -> is_measure_measurable_function mu (E f g) ->
  L2 f = s%:E -> L2 g = t%:E ->
  exists b : R, I (pair f g) b /\ `|b| <= M*s*t.
Proof.
move=> hF hG hE hs ht.
have [b [hb hB]] := @elliptic_partial_energy_l2_bound R X H N hN mu hm A
  (Pw f) (Pw g) M hM hCoeff hF hG hE s t hs ht.
exists b; split=> //.
apply: (measure_integral_graph_equivalent _ hb)=> x z.
rewrite elliptic_partial_energy_integrand_graph real_total_integrand_graph.
split.
- move=> [u [v [hu [hv hz]]]].
  change (f x = u) in hu; change (g x = v) in hv.
  by rewrite hu hv.
by move=> h; exists (f x), (g x).
Qed.

Theorem giusti_10_1_frozen_weak_cutoff_energy (u : X -> H) (u_j : nat -> X -> H)
    (s alpha a : R) (s_j a_j d_j : nat -> R) :
  Meas u -> L2 u = s%:E -> I (pair u u) a ->
  (forall j, Meas (u_j j) /\ L2 (u_j j) = (s_j j)%:E /\ I (pair (u_j j) (u_j j)) (a_j j)) ->
  (forall j, Meas (fun x => u_j j x-u x) /\ L2 (fun x => u_j j x-u x) = (d_j j)%:E /\
    is_measure_measurable_function mu (E (u_j j) (fun x => u_j j x-u x)) /\
    is_measure_measurable_function mu (E u (fun x => u_j j x-u x))) ->
  Lim s_j s -> Lim (fun j => (s_j j)^+2) (s^+2) -> Lim d_j 0 ->
  (forall j, alpha*(s_j j)^+2 <= a_j j) -> alpha*s^+2 <= a.
Proof.
move=> hU hs ha hSmooth hDiff hS hS2 hD hFrozen.
have hErr j : `|a_j j-a| <= M*(s_j j+s)*d_j j.
  pose d x := u_j j x-u x.
  have [p [hp hP]] := @giusti_10_1_mixed_quadratic_bound (u_j j) d (s_j j) (d_j j)
    (hSmooth j).1 (hDiff j).1 (hDiff j).2.2.1 (hSmooth j).2.1 (hDiff j).2.1.
  have [q [hq hQ]] := @giusti_10_1_mixed_quadratic_bound u d s (d_j j)
    hU (hDiff j).1 (hDiff j).2.2.2 hs (hDiff j).2.1.
  have e : (fun x => pair (u_j j) d x+pair u d x) =
      fun x => pair (u_j j) (u_j j) x-pair u u x.
    apply: funext=> x.
    have hb := (elliptic_form_symmetric_bilinear (A x)).1.
    rewrite /d !(bilBr hb) (elliptic_form_symmetric_bilinear (A x)).2.
    ring.
  have hi := real_total_integral_add hm hp hq.
  rewrite e in hi.
  have eA := EFin_inj (measure_integral_unique (real_total_integral_subtract hm (hSmooth j).2.2 ha) hi).
  have eR : M*(s_j j+s)*d_j j = M*s_j j*d_j j+M*s*d_j j by ring.
  rewrite eA eR.
  exact: le_trans (ler_normD _ _) (lerD hP hQ).
have hResult : Lim a_j a.
  apply: real_error_extended_order_limit=> epsilon hepsilon.
  have [J hJ] := @extended_finite_order_limit_error R s_j s 1 hS ltr01.
  pose B := M*(`|s|+`|s|+1).
  have hB : 0 <= B by rewrite /B mulr_ge0 ?ltW // !addr_ge0 ?normr_ge0 ?ler01.
  have hDen : 0 < B+1 by lra.
  have he : 0 < epsilon/(B+1) by rewrite divr_gt0.
  have [K hK] := @extended_finite_order_limit_error R d_j 0 _ hD he.
  exists (maxn J K)=> j hj.
  have /andP[hJj hKj] : ((J <= j) && (K <= j))%N by rewrite -geq_max.
  have hSj := hJ j hJj.
  have hDj := hK j hKj.
  rewrite subr0 in hDj.
  have hSbound : s_j j+s <= `|s|+`|s|+1.
    have hJ' : s_j j-s < 1 := le_lt_trans (ler_norm _) hSj.
    rewrite ltrBlDr in hJ'.
    have hs0 := ler_norm s.
    lra.
  have hDj0 : 0 <= d_j j.
    have hp : (1:R) <= 2 by rewrite ler1n.
    have h := @measure_lp_norm_nonnegative R X H N hN mu 2 (Pw (fun x => u_j j x-u x))
      hm hp (hDiff j).1.
    by rewrite (hDiff j).2.1 lee_fin in h.
  have hUpper := @ler_wpM2r R _ hDj0 _ _ (@ler_wpM2l R M (ltW hM) _ _ hSbound).
  apply: le_lt_trans (le_trans (hErr j) hUpper) _.
  change (is_true (B*d_j j < epsilon)).
  rewrite (ger0_norm hDj0) ltr_pdivlMr // in hDj.
  rewrite [d_j j*(B+1)]mulrC in hDj.
  have hB1 : B <= B+1 by rewrite lerDl ler01.
  exact: le_lt_trans (ler_wpM2r hDj0 hB1) hDj.
have hScaled := @real_scalar_order_limit R (fun j => (s_j j)^+2) (s^+2) alpha hS2.
have hLe := @extended_order_limits_comparison R _ _ _ _ hScaled hResult (fun j => lee_tofin (hFrozen j)).
by rewrite lee_fin in hLe.
Qed.
End BoundaryFrozenWeakEnergy.
