(** Giusti (2003), Lemma 5.1, p. 150, and Theorem 10.15, p. 368.
    The constant-coefficient coercivity on smooth tests and the
    energy bound used as the L2 endpoint of interpolation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanHomInnerCharts EuclideanRankOneInner
  EuclideanLebesgueDimensions FiniteCoordinates HomCompositionDeterminant
  SymmetricForms CurrentMapDifferential
  EllipticSystemForms EllipticLegendreSufficiency EllipticTestExtension
  MeasureUP MeasureSubsetIntegral MeasureRestriction RestrictedIntegralIdentity
  MeasureIntegralUniqueness MeasurableFunctionUP PartialFunctionBasic
  RealSubsetIntegralGraph SummableRealFunctionUP Bilinear ExtendedPositivePower
  RealPowerNaturalHausdorff EllipticL2 EllipticL2SquaredIntegral
  EllipticL2PairingBound EllipticPairingGraphs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConstantCoefficientCoercivity.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation A := (S_m H R^o 2).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation W := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation rank_one := (@euclidean_rank_one_hom R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

(** Source for [giusti_5_1_smooth_test_coercivity]: Lemma 5.1,
    restricted to smooth tests. Giusti derives coercivity by Fourier analysis.
    This proof uses the finite cosine kernels of Federer 5.2.3.
    Extension by zero matches the gradient and energy integrals
    on the original open domain. *)
Theorem giusti_5_1_smooth_test_coercivity (U : set X) (a : A)
    (c : R) (u : X -> Y) :
  0 < c ->
  (forall v w, c * (inner_norm hX v)^+2 * (inner_norm hY w)^+2 <=
    elliptic_form_value a (rank_one v w) (rank_one v w)) ->
  is_elliptic_system_test U u ->
  let Du := @current_map_differential R m k U u in
  exists d e : R, is_elliptic_gradient_square U Du d /\
    is_elliptic_energy U (fun _ => a) Du Du e /\ c*d <= e.
Proof.
move=> hc hRank hu Du.
have hStrong := elliptic_legendre_hadamard_sufficiency hc hRank.
have hFull := elliptic_test_whole_extension hu.
have [hOn hOff] := elliptic_test_restricted_gradient hu.
have [e [d [he [hd hBound]]]] := hStrong.2 u hFull.
pose D0 := @current_map_differential R m k setT u.
pose q (f : X -> H) (x : T) := (N (f x))^+2.
pose b (f : X -> H) (x : T) := elliptic_form_value a (f x) (f x).
have hSub (p p0 : T -> R) v :
    (forall x, U x -> p0 x = p x) -> (forall x, ~ U x -> p0 x = 0) ->
    is_measure_subset_integral Leb setT (real_total_integrand p0) v ->
    is_measure_subset_integral Leb (U : set T) (real_total_integrand p) v.
  move=> hP hP0 hI.
  apply: (@real_subset_integral_total R T Leb U p p0 v hP hP0).2.
  exact: ((@real_subset_integral_total R T Leb setT p0 p0 v
    (fun _ _ => erefl _) (fun _ hx => False_rect _ (hx Logic.I))).1 hI).
exists d,e; split; last split; last exact: hBound.
- apply: (hSub (q Du) (q D0) _ _ _ hd).
  + by move=> x hx; rewrite /q /D0 /Du hOn.
  + by move=> x hx; rewrite /q /D0 hOff // inner_norm0 expr0n.
- apply: (hSub (b Du) (b D0) _ _ _ he).
  + by move=> x hx; rewrite /b /D0 /Du hOn.
  + by move=> x hx; rewrite /b /D0 hOff // (bil0l (elliptic_form_symmetric_bilinear a).1).
Qed.

(** Source for [giusti_10_15_l2_energy_bound]: the first estimate
    in the proof of Theorem 10.15, after testing (10.57) by the
    solution. The two sides of the tested equation give the
    same real value e, bounded by Cauchy–Schwarz on the data. *)
Lemma giusti_10_15_l2_energy_bound (c s t e : R) :
  0 < c -> 0 <= s -> 0 <= t -> c*s^+2 <= e -> e <= s*t -> s <= c^-1*t.
Proof.
move=> hc hs ht hCoercive hCS.
case: (eqVneq s 0)=> [->|hs0].
- by rewrite mulr_ge0 // invr_ge0 ltW.
- have hsP : 0 < s by rewrite lt_neqAle eq_sym hs0 hs.
  have h := le_trans hCoercive hCS.
  rewrite expr2 mulrA (mulrC s t) ler_pM2r // in h.
  have hi : 0 <= c^-1 by rewrite invr_ge0; exact: ltW hc.
  by move: (ler_wpM2l hi h); rewrite mulrA mulVf ?gt_eqF // mul1r.
Qed.

(** Source for [giusti_10_15_smooth_solution_gradient_bound]:
    the L2 endpoint in the proof of Theorem 10.15, p. 368,
    when the candidate solution itself is a smooth test.
    Test (10.57) by that solution, use Lemma 5.1 and bound the
    right-hand side by the L2 norms of Du and F. *)
Theorem giusti_10_15_smooth_solution_gradient_bound
    (U : set T) (a : A) (c : R) (u : X -> Y) (F : X -> H) (s t : R) :
  measure_measurable Leb U -> 0 < c ->
  (forall v w, c * (inner_norm hX v)^+2 * (inner_norm hY w)^+2 <=
    elliptic_form_value a (rank_one v w) (rank_one v w)) ->
  is_elliptic_system_test U u ->
  let mu := measure_restrict Leb U in
  let Du := @current_map_differential R m k U u in
  let f := partial_function_total (Du : T -> W) in
  let g := partial_function_total (F : T -> W) in
  @is_measure_measurable_function R T W mu f ->
  @is_measure_measurable_function R T W mu g ->
  elliptic_l2_norm mu f = s%:E -> elliptic_l2_norm mu g = t%:E ->
  (forall theta, is_elliptic_system_test U theta ->
    let Dtheta := @current_map_differential R m k U theta in
    exists e : R, is_elliptic_energy U (fun _ => a) Dtheta Du e /\
      is_measure_subset_integral Leb U (real_total_integrand
        (fun x => Q (Dtheta x) (F x))) e%:E) ->
  s <= c^-1*t.
Proof.
move=> hU hc hRank hu mu Du f g hf hg hs ht hEq.
have hm := euclidean_lebesgue_is_measure R m.
have hmu := measure_restrict_is_measure hm U.
have hs0 := elliptic_l2_norm_nonnegative hmu hf.
have ht0 := elliptic_l2_norm_nonnegative hmu hg.
rewrite hs lee_fin in hs0; rewrite ht lee_fin in ht0.
have [d [e [hd [he hCoercive]]]] := giusti_5_1_smooth_test_coercivity hc hRank hu.
have hD := elliptic_total_l2_squared_integral hmu hf.
rewrite hs /extended_positive_power (real_power_natural_exponent 2%N hs0) in hD.
have hd' := (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hU).2 hd.
have ed := EFin_inj (measure_integral_unique hd' hD).
have [v [hv hvF]] := hEq u hu.
have ev := EFin_inj (measure_integral_unique he hv).
have hvI := (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hU).2 hvF.
have hPair := (@elliptic_total_pairing_integral_iff R T H Q mu Du F v%:E).2 hvI.
have hBasis := @hom_rank_one_baseP R X Y m k
  (@coordinate_basis R m) (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [z [hz hBound]] := elliptic_l2_pairing_bound hBasis hmu hf hg hs ht.
have ez := EFin_inj (measure_integral_unique hz hPair).
rewrite ed ev in hCoercive; rewrite ez in hBound.
exact: (giusti_10_15_l2_energy_bound hc hs0 ht0 hCoercive
  (le_trans (ler_norm _) hBound)).
Qed.

End ConstantCoefficientCoercivity.
