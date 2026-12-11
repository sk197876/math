(** Giusti (2003), Lemma 3.4, pp. 95–96. The Lipschitz
    approximants to the upper-half-ball function reflect to
    Lipschitz functions on the full ball. Their weak partials
    agree almost everywhere with the reflected signed partials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  FiniteCoordinates EuclideanLebesgueDimensions EuclideanBallVolume Hom HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP CoveringFamilyUP ClassOneWeakHarmonic.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLipschitzProduct.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLipschitz BoundaryReflectionWeakPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionLipschitzWeak.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation e := (@coordinate_basis R m).
Variables (r p : R).
Hypotheses (hr : 0 < r) (hp : 1 < p).
Local Notation ball := [set x : T | NX x < r].
Local Notation upper := [set x : T | NX x < r /\ 0 < x ord0].
Local Notation closed_upper := [set x : T | NX x < r /\ 0 <= x ord0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hb := (@giusti_10_3_round_patch_interior R n r).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation sgn i := (if i == ord0 then (-1:R) else 1).
Definition giusti_3_4_reflected_partial (i : 'I_m) (du : X -> R) (x : X) : R :=
  if x ord0 < 0 then sgn i*du (fold x) else du (fold x).

Local Lemma giusti_3_4_open_upper_patch : upper = [set x : T | 0 < @coordinate_head R n x] `&` ball.
Proof. by apply/seteqP; split=> x [h1 h2]; split. Qed.
Lemma giusti_3_4_open_upper_interior x : upper x -> norm_domain_interior NX upper x.
Proof.
rewrite giusti_3_4_open_upper_patch.
exact: (@giusti_10_3_round_half_patch_measure R n r hr).1 x.
Qed.
Local Notation hUp := giusti_3_4_open_upper_interior.
Local Notation W H0 i := (has_weak_derivative H0 (gt_one_coordinate_multiindex i)).

Theorem giusti_3_4_reflect_lipschitz_weak_partials (v : X -> R^o) (B0 C0 : R) (i : 'I_m) :
  0 <= B0 -> 0 <= C0 ->
  (forall x, closed_upper x -> `|v x| <= B0) ->
  (forall x y, closed_upper x -> closed_upper y -> `|v x-v y| <= C0*NX (x-y)) ->
  let V := (fun x => v (fold x)) in
  exists dv dV : X -> R,
    L upper v /\ L upper dv /\ L ball V /\ L ball dV /\
    W hUp i v dv /\ W hb i V dV /\
    measure_almost_everywhere (mu ball) [set x : T | dV x=giusti_3_4_reflected_partial i dv x].
Proof.
move=> hB hL hVB hLip V.
have [hVB0 hVL] := @giusti_3_4_even_lipschitz_approximation R n r v B0 C0 hL hVB hLip.
have hLocal x : upper x -> closed_upper x by move=> [hx hx0]; split=> //; exact: ltW hx0.
have hUpper : measure_measurable Leb upper /\ exists a : R, 0 <= a /\ (mu upper) setT=a%:E.
  rewrite giusti_3_4_open_upper_patch; exact: (@giusti_10_3_round_half_patch_measure R n r hr).2.
have [hUM [a [ha hA]]] := hUpper.
have hBM := @giusti_10_3_round_patch_measurable R n r.
pose b := (@euclidean_unit_ball_volume R m)*r^+m.
have hb0 : 0 <= b by rewrite /b mulr_ge0 ?exprn_ge0 ?ltW //; exact: (@euclidean_unit_ball_volumeE R m).2.
have hB0 : (mu ball) setT=b%:E.
  rewrite /measure_restrict setIT.
  have eB : ball = metric_open_ball (0:T) r.
    apply/seteqP; split=> x; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN; by [].
  by rewrite eB; exact: (@elliptic_open_ball_measure R m 0 r hr).
have [dv [hVU [hDVU [_ [hAe hW]]]]] := @gt_7_3_lipschitz_classical_first_weak_derivative R m upper hUp hUM i
  v p a B0 C0 hp ha hA hB hL (fun x hx => @hVB x (@hLocal x hx))
  (fun x y hx hy => @hLip x y (@hLocal x hx) (@hLocal y hy)).
have [dV [hVfull [hDVfull [_ [hAE hWeak]]]]] := @gt_7_3_lipschitz_classical_first_weak_derivative R m ball hb hBM i
  V p b B0 C0 hp hb0 hB0 hB hL hVB0 hVL.
exists dv,dV; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
have hFold := @giusti_3_4_folded_weak_partial_ae R n r v i dv dV hAe hAE.
apply: (@measure_almost_everywhere_mono R T (mu ball)
  (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) ball) _ _ _ hFold)=> x hx.
rewrite /giusti_3_4_reflected_partial.
case: (ltP (x ord0) 0)=> hd.
- by move: hx; rewrite /= hd.
by move: hx; rewrite /= (le_gtF hd) /giusti_3_4_flat_fold (le_gtF hd).
Qed.
End BoundaryReflectionLipschitzWeak.
