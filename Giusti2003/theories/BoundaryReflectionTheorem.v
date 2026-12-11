(** Giusti (2003), Lemma 3.4, pp. 95–96. The value reflects
    evenly, the tangential partials reflect evenly, and the normal
    partial reflects oddly. The weak identity on the full ball
    follows from the translated approximants on smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ring topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  EuclideanLebesgueDimensions FiniteCoordinates EuclideanBallVolume OrthogonalMaps
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ClassOneWeakHarmonic CoveringFamilyUP RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryRoundPatchMeasure BoundaryWeakDerivativeCover.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLp BoundaryReflectionLipschitzWeak
  BoundaryReflectionFromInwardApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionTheorem.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation B r := [set x : E | NX x < r].
Local Notation mu W := (measure_restrict Leb W).
Variables r p : R.
Hypotheses (hr : 0 < r) (hp : 1 < p).
Local Notation hU := (@giusti_3_4_open_upper_interior R n r hr).
Local Notation hB t := (@giusti_10_3_round_patch_interior R n t).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation d i := (gt_one_coordinate_multiindex i).
Local Notation mass := ((@euclidean_unit_ball_volume R m)*r^+m).

Theorem giusti_3_4_even_reflection_of_weak_partial (i : 'I_m) (u w : E -> R) :
  L (U r) u -> L (U r) w -> has_weak_derivative hU (d i) u w ->
  let v := (fun x => u (fold x)) in
  let z := @giusti_3_4_reflected_partial R n i w in
  L (B r) v /\ L (B r) z /\ has_weak_derivative (hB r) (d i) v z /\
  N (B r) v = real_power 2 p^-1 * N (U r) u /\ N (B r) z = real_power 2 p^-1 * N (U r) w.
Proof.
move=> hu hw hWeak v z.
have hBM := @giusti_10_3_round_patch_measurable R n r.
have hInv x : B r (Q x) <-> B r x.
  by rewrite /= (@orthogonal_map_norm R _ _ _ _ hX hX Q (@giusti_3_4_flat_reflection_orthogonal R n) x).
have hUM := (@giusti_10_3_round_half_patch_measure R n r hr).2.
have eU : [set x : E | 0 < @coordinate_head R n x] `&` B r = U r.
  by apply/seteqP; split=> x [h1 h2]; split.
have eU' : B r `&` [set x : E | 0 < x ord0] = U r.
  by apply/seteqP; split=> x [h1 h2]; split.
rewrite eU -eU' in hUM.
have [_ [a [ha hA]]] := hUM.
have hLp s f : `|s| = 1 -> L (U r) f ->
    let z := (fun x : E => (if x ord0 < 0 then s else 1)*f (fold x)) in
    L (B r) z /\ N (B r) z=real_power 2 p^-1 * N (U r) f.
  move=> hs hf z0.
  have hf' : L (B r `&` [set x : E | 0 < x ord0]) f by rewrite eU'.
  have h := @giusti_3_4_reflection_lp R n (B r) p a hBM hInv hp ha hA f s hf' hs.
  by rewrite eU' in h.
have eV : (fun x : E => (if x ord0 < 0 then (1:R) else 1)*u (fold x)) = v.
  by apply: funext=> x; case: (x ord0 < 0); rewrite mul1r.
have [hV eNormV] : L (B r) v /\ N (B r) v=real_power 2 p^-1 * N (U r) u.
  have h := @hLp 1 u (@normr1 R) hu.
  by rewrite eV in h.
pose s := (if i == ord0 then (-1:R) else 1).
have hs : `|s| = 1 by rewrite /s; case: (i == ord0); rewrite ?normrN normr1.
have eZ : (fun x : E => (if x ord0 < 0 then s else 1)*w (fold x)) = z.
  by apply: funext=> x; rewrite /z /giusti_3_4_reflected_partial /s; case: (x ord0 < 0); rewrite ?mul1r.
have [hZ eNormZ] : L (B r) z /\ N (B r) z=real_power 2 p^-1 * N (U r) w.
  have h := @hLp s w hs hw.
  by rewrite eZ in h.
split=> //; split=> //; split; last by split.
have hMass0 : 0 <= mass by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (@euclidean_unit_ball_volumeE R m).2.
have hMass : (mu (B r)) setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eB : B r = metric_open_ball (0:E) r.
    apply/seteqP; split=> x; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN; by [].
  by rewrite eB; exact: (@elliptic_open_ball_measure R m 0 r hr).
have hLoc f := @gt_7_22_lp_locally_integrable R m (B r) p mass f hp hMass0 hMass.
pose Phi (V : set XT) := exists s : R, 0 < s /\ s < r /\ V = B s.
have hPhi (V : set XT) : Phi V -> open V.
  move=> [t [_ [_ ->]]].
  rewrite openE=> x hx.
  exact: (norm_domain_interior_neighbourhood GX (B t) x).1 (@hB t x hx).
have hCover : B r = \bigcup_(V in Phi) V.
  apply/seteqP; split=> x.
  - move=> hx; pose t := (NX x+r)/2.
    have htX : NX x < t.
      have e : NX x*(2:R)=NX x+NX x by ring.
      by rewrite /t ltr_pdivlMr ?ltr0n // e ltrD2l.
    have ht : 0 < t := le_lt_trans (inner_norm_nonnegative hX x) htX.
    have htR : t < r.
      have e : r*(2:R)=r+r by ring.
      by rewrite /t ltr_pdivrMr ?ltr0n // e ltrD2r.
    by exists (B t); [exists t|exact: htX].
  move=> [V [t [_ [ht ->]]] hx].
  exact: lt_trans hx ht.
apply: (@giusti_10_3_weak_derivative_from_cover R m (B r) Phi (hB r) hPhi (esym hCover)
  1%N (d i) v z (hLoc _ hV) (hLoc _ hZ)).
move=> V hPatch.
have [t [ht [htr eT]]] := hPatch.
subst V.
have e : @giusti_10_3_patch_interior R m Phi hPhi (B t) hPatch = hB t.
  exact: Prop_irrelevance.
rewrite e.
have eR : lt_trans ht htr = hr := Prop_irrelevance _ _.
have hWeak' : has_weak_derivative (@giusti_3_4_open_upper_interior R n r (lt_trans ht htr)) (d i) u w.
  by rewrite eR.
have hLocal := @giusti_3_4_local_even_reflection R n t r p ht htr hp i u w hu hw hWeak'.
exact hLocal.2.2.1.
Qed.
End BoundaryReflectionTheorem.
