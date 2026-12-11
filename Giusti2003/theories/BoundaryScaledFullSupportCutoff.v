(** Giusti (2003), section 10.2, Proposition 10.3.
    A fixed cutoff for concentric half-cubes of radii a and 1, with support in the full cube,
    yields cutoffs for ar and r with derivative bound L/r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  FiniteCoordinates HilbertFormCompactness RealNormUP Hom TensorUP NormDifferentialUP NormDifferentialLinear
  NormDifferentialChain NormDifferentialLocal NormDifferentialDirectional NormOpenDomainLaws NormClassOneUP NormRegularity NormRegularityOperations
  NormMetricScaleContinuity.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeDilation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScaledFullSupportCutoff.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Q := (@giusti_10_7_half_cube R n).

Theorem giusti_10_35_scaled_full_support_cutoff a : 0 < a -> a < 1 ->
  exists L : R, 0 <= L /\ forall r : R, 0 < r ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (K : set E),
    norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX NS setT eta J /\
    compact K /\ K `<=` (@giusti_10_20_full_cube R n r) /\
    (forall x, Q (r*a) x -> eta x = 1 /\ J x = 0) /\
    (forall x, ~ K x -> eta x=0 /\ J x=0) /\ (forall x, `|eta x| <= 1) /\
    (forall x y, `|J x y| <= (L/r)*NX y).
Proof.
move=> ha hOne.
have [w [Dw [C [L [hInf [hOneW [hC [hC1 [hPlateau [hOff [hWB [hL hDW]]]]]]]]]]]] :=
  @giusti_10_20_half_cube_cutoff_with_full_support R n a 1 ha hOne.
exists L; split=> // r hr.
pose T : Hom X X := r^-1*:hom_of_linear (linear_id X).
pose s (x : E) : E := r*:x.
pose U : E -> E := T.
pose eta x := w (T x).
pose K := (s @` C : set E).
have eT x : T x=r^-1*:x by rewrite /T hom_scaleE hom_of_linearE.
have hTR : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr.
have hT : norm_bounded_linear NX NX T.
  exists r^-1; split=> // x; by rewrite eT inner_normZ (ger0_norm hTR).
have hEtaInf j : norm_class GX GS setT eta j.
  have h := @norm_class_linear R X X NX NX GX GX setT T j (fun x _ => norm_full_domain_interior NX x) hT.
  exact: (norm_class_compose_on (fun _ _ => Logic.I) h (hInf j)).
have [J hEta] := (norm_class_firstP GX GS setT eta).1 (hEtaInf 1%N).
have eJ x : J x = hom_comp (Dw (T x)) T.
  have hx := norm_full_domain_interior NX x.
  have hDT := @norm_differential_linear R X X NX NX GX GX setT x T hx hT.
  have hDW0 := @norm_class_one_differential R X R^o NX NS setT w Dw hOneW (T x) Logic.I.
  have hD := norm_differential_chain GX GX GS hDT hDW0.
  have hDT0 := @norm_differential_restrict R X R^o NX NS _ setT eta x _
    (fun _ _ => conj Logic.I Logic.I) hx hD.
  exact: (norm_differential_unique GX GS (@norm_class_one_differential R X R^o NX NS setT eta J hEta x Logic.I) hDT0).
have hSC : continuous s.
  apply: (@metric_fixed_lipschitz_continuous R E E s r (ltW hr))=> x y.
  by rewrite !inner_metric_distanceE /s -scalerBr inner_normZ (ger0_norm (ltW hr)).
have hK : compact K := continuous_compact (continuous_subspaceT hSC) hC.
have hTU x : C (U x) <-> K x.
  split.
  - move=> hx; exists (U x); first exact hx.
    by rewrite /s /U eT scalerA mulfV ?gt_eqF // scale1r.
  move=> [y hy <-].
  by rewrite /U eT /s scalerA mulVf ?gt_eqF // scale1r.
have hOut x : ~ K x -> eta x=0 /\ J x=0.
  move=> hx.
  have hC0 : ~C (U x) by move=> h; exact: hx ((hTU x).1 h).
  have [hW hDW0] := hOff (U x) hC0.
  split; first exact: hW.
  rewrite eJ -/U hDW0; apply: hom_ext=> y; by rewrite hom_compE !hom_zeroE.
have eQ t : U @^-1` (Q t) = Q (r*t).
  have eU : U = (fun x : E => (r^-1*:x : E)) by apply: funext=> x; rewrite /U eT.
  by rewrite eU giusti_10_7_inverse_dilation_half_cube.
exists eta,J,K; split; first exact hEtaInf.
split; first exact hEta.
split; first exact hK.
split.
- move=> x hx i.
  have hi := @hC1 (U x) ((hTU x).2 hx) i.
  have /andP[hl hu] := hi.
  rewrite /U eT ffunE in hl hu.
  change (is_true (-1 < r^-1*x i)) in hl.
  change (is_true (r^-1*x i < 1)) in hu.
  apply/andP; split.
  + have h : r*(-1) < r*(r^-1*x i) by rewrite (ltr_pM2l hr).
    by rewrite mulrN mulr1 mulrA mulfV ?gt_eqF // mul1r in h.
  have h : r*(r^-1*x i) < r*1 by rewrite (ltr_pM2l hr).
  by rewrite mulr1 mulrA mulfV ?gt_eqF // mul1r in h.
split.
- move=> x hx.
  have h : (U @^-1` Q a) x by rewrite eQ.
  have [hW eDW] := @hPlateau (U x) h.
  split; first exact hW.
  rewrite eJ -/U eDW; apply: hom_ext=> y; by rewrite hom_compE !hom_zeroE.
split; first exact hOut.
split; first by move=> x; exact: hWB.
move=> x y; rewrite eJ hom_compE.
apply: le_trans (hDW (T x) (T y)) _.
by rewrite eT inner_normZ (ger0_norm hTR) mulrA.
Qed.
End BoundaryScaledFullSupportCutoff.
