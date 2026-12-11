(** Giusti (2003), Lemma 3.4, pp. 95–96. Reflect the inwardly
    translated smooth approximants on a smaller half-ball, then
    pass the value and the signed partial through the strong limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  FiniteCoordinates EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  RealPower FunctionLatticeSeminormUP TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarCutoff ReciprocalSequenceLimits ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation MollificationLpRestriction.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLipschitzWeak BoundaryReflectionLimit
  BoundaryInwardApproximation BoundaryMollificationRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionFromInwardApproximation.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation C r := [set x : E | NX x < r /\ 0 <= x ord0].
Local Notation B r := [set x : E | NX x < r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variables s r p : R.
Hypotheses (hs : 0 < s) (hsr : s < r) (hp : 1 < p).
Local Notation hOpen t ht := (@giusti_3_4_open_upper_interior R n t ht).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Local Notation Weak t ht i f w := (has_weak_derivative (hOpen t ht) (gt_one_coordinate_multiindex i) f w).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation err f g := (fun x : E => f x-g x).

Theorem giusti_3_4_local_even_reflection (i : 'I_m) (u w : E -> R) :
  L (U r) u -> L (U r) w -> Weak r (lt_trans hs hsr) i u w ->
  let v := (fun x => u (fold x)) in
  let z := @giusti_3_4_reflected_partial R n i w in
  L (B s) v /\ L (B s) z /\
  has_weak_derivative (@giusti_10_3_round_patch_interior R n s) (gt_one_coordinate_multiindex i) v z /\
  N (B s) v = real_power 2 p^-1 * N (U s) u /\ N (B s) z = real_power 2 p^-1 * N (U s) w.
Proof.
move=> hu hw hWeak v z.
have hMeas t (ht : 0 < t) : measure_measurable Leb (U t).
  have eU : [set x : E | 0 < @coordinate_head R n x] `&` B t = U t.
    by apply/seteqP; split=> x [h1 h2]; split.
  by rewrite -eU; exact: (@giusti_10_3_round_half_patch_measure R n t ht).2.1.
have hSub : U s `<=` U r by move=> x [hx hN]; split=> //; exact: lt_trans hx hsr.
have hRestrict f : L (U r) f -> L (U s) f.
  move=> hf.
  have hCut := (@gt_7_2_zero_extension_lp_isometry R E Leb hLeb p (ltW hp) (U r)
    (hMeas r (lt_trans hs hsr)) f hf).1.
  exact: (@giusti_3_6_mollification_restriction_bound R E Leb hLeb p (ltW hp) (U s)
    (hMeas s hs) (@total_scalar_cutoff R E (U r) f) f hCut
    (fun x hx => @total_scalar_cutoff_on R E (U r) f x (hSub x hx))).1.
have hUs := hRestrict u hu.
have hWs := hRestrict w hw.
pose eps j := ((j.+1%:R : R)^-1).
have he j : 0 < eps j by rewrite /eps invr_gt0 ltr0n.
have hChoose j : exists f : (E -> R)*(E -> R),
    L (U s) f.1 /\ L (U s) f.2 /\ Weak s hs i f.1 f.2 /\
    N (U s) (err f.1 u) < eps j /\ N (U s) (err f.2 w) < eps j /\
    exists b c : R, 0 <= b /\ 0 <= c /\
      (forall x, C s x -> `|f.1 x| <= b) /\
      (forall x y, C s x -> C s y -> `|f.1 x-f.1 y| <= c*NX (x-y)).
  have [f [g h]] := @giusti_3_6_inward_lipschitz_weak_approximation R n s r p hs hsr hp
    i u w hu hw hWeak (eps j) (he j).
  by exists (f,g).
have [F hF] := choice hChoose.
pose f j := (F j).1.
pose g j := (F j).2.
have hNonneg y : L (U s) y -> 0 <= N (U s) y :=
  @function_seminorm_nonnegative R E _ _ (@finite_total_scalar_lp_norm_laws R E (mu (U s)) (hm (U s)) p%:E) y.
have limit (a : E -> R) (a_j : nat -> E -> R) : L (U s) a ->
    (forall j, L (U s) (a_j j) /\ N (U s) (err (a_j j) a) < eps j) ->
    extended_order_limit (fun j => (N (U s) (err (a_j j) a))%:E) 0.
  move=> ha haJ.
  apply: (@reciprocal_natural_error_limit R)=> j.
  have h := @total_scalar_lp_subtract R E (mu (U s)) (hm (U s)) p%:E _ _ (haJ j).1 ha.
  by rewrite (ger0_norm (hNonneg _ h)); exact: ltW (haJ j).2.
have hLf := @limit u f hUs (fun j => conj (hF j).1 (hF j).2.2.2.1).
have hLg := @limit w g hWs (fun j => conj (hF j).2.1 (hF j).2.2.2.2.1).
exact: (@giusti_3_4_reflect_weak_partial_of_lipschitz_approximation R n s p hs hp
  i u w f g hUs hWs (fun j => conj (hF j).1 (hF j).2.1)
  hLf hLg (fun j => (hF j).2.2.2.2.2) (fun j => (hF j).2.2.1)).
Qed.
End BoundaryReflectionFromInwardApproximation.
