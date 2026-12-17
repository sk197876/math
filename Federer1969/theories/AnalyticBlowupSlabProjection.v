(** Federer (1969), 4.3.18, p. 459. The spatial projection
    preserves the compact rectifiable witnesses in the slab
    decomposition and decreases their masses by 4.1.14, p. 370. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanBlockLinearMaps CoareaPerturbationBound LipschitzUP LipschitzBasic SmoothCompactSet
  NormRegularity NormClassOneUP CurrentSpaces CurrentMassSealed CurrentEuclideanLinearSmooth
  CurrentPushforwardSealed CurrentProperSupport CurrentCompactMapProper
  FlatCurrentsUP IntegralCurrentClassesUP RectifiableCurrentBasic RectifiableCurrentPushforward
  AdmissibleDeformationRectifiableRestriction IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSmoothPushforward CurrentLipschitzCompactImage
  CurrentNormalLipschitzMassBound CurrentBoundary CurrentSupportGeometry CurrentSliceFlatLength
  RectifiableCurrentAlgebra TopologicalGroupUP LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabProjection.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation T j := (real_norm_metric_space (hN j)).
Local Notation Full j := (@setT (X j)).
Local Notation hFull j := (fun x : X j => fun _ : True => @norm_full_domain_interior R (X j) (N j) x).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation C i m := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation Rect i m := (@is_rectifiable_current R h2 i (Full i) (hFull i) m).
Local Notation M i m := (@CurrentMass.value R h2 i m (Full i) (hFull i)).
Local Notation Proper m P := (@is_current_proper_on_support R h2 d n m
  (Full d) (hFull d) (Full n) P q Range).
Local Notation image m P hp := (@CurrentPushforward.value R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) P q Range hq hp).

Local Lemma blowup_slab_projection_bound : @is_metric_lipschitz_bound R (T d) (T n) (Full d) q 1.
Proof.
split; first exact: ler01.
move=> x y _ _.
change (N n (q x - q y) <= 1 * N d (x - y)).
by rewrite -linearB mul1r; exact: ((@coarea_block_projection_norms R 1 n (x-y)).2).
Qed.
Local Notation hL := (@metric_lipschitz_is_local R (T d) (T n) (Full d) q
  (ex_intro _ 1 (conj ltr01 blowup_slab_projection_bound))).

(** Source for [analytic_blowup_slab_projection_proper]: the
    compact-support criterion in 4.1.7, p. 359, on the
    slab pieces in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_slab_projection_proper m (P : C d m) : Rect d m P -> Proper m P.
Proof.
move=> hP.
exact: (@current_compact_map_proper R h2 d n m (Full d) (Full n) (hFull d) P q Range
  (norm_class_continuous (hq 0%N)) (rectifiable_current_compact_support hP)).
Qed.

(** Source for [analytic_blowup_slab_projection_bounds]: the
    mass bound for the projected slab and its residual in
    Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_slab_projection_bounds m (P : C d m) (hP : Rect d m P) (hp : Proper m P) :
  Rect n m (image m P hp) /\ (M n m (image m P hp) <= M d m P)%E.
Proof.
have [K hK] := hP.
have hPK := @rectifiable_current_flat_supported R h2 d m (Full d) (hFull d) K P hK.
pose hF : @is_flat_current R h2 d m (Full d) (hFull d) P := ex_intro _ K hPK.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 d n m (Full d) (Full n)
  (hFull d) (hFull n) q Range hL P hF.
have eQ : Q = image m P hp := @current_flat_lipschitz_pushforward_smooth R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) q Range hL P hF hq hp.
rewrite -eQ.
split.
  have h := @rectifiable_current_lipschitz_pushforward R h2 d n m
    (Full d) (Full n) (hFull d) (hFull n) q Range hL K P hF hK.
  exists (@current_lipschitz_compact_image R d n (Full d) (Full n) (hFull d) q Range hL K).
  exact h.
have hLaw := @CurrentFlatLipschitzPushforward.laws R h2 d n m (Full d) (Full n)
  (hFull d) (hFull n) q Range hL P hF.
have hKBound : @is_metric_lipschitz_bound R (T d) (T n) (smooth_compact_carrier K) q 1.
  split; first exact: ler01.
  by move=> x y _ _; exact: blowup_slab_projection_bound.2 x y Logic.I Logic.I.
have h := @current_flat_lipschitz_image_mass_bound R h2 d n m (Full d) (Full n)
  (hFull d) (hFull n) q Range hL K P Q 1 hPK (rectifiable_current_is_flat_finite_mass hP).2
  (hLaw.2 K hPK) hKBound.
by rewrite expr1n mul1e in h.
Qed.

(** Source for [analytic_blowup_slab_projection_near]: the
    projected residual and filling give the local flat bound
    of Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_slab_projection_near m (A : C d m) (B : C d m.+1)
    (hA : Rect d m A) (hB : Rect d m.+1 B) (ha : Proper m A) (hb : Proper m.+1 B)
    (W : set (T n)) (δ : R) (D : C n m) :
  (M d m A + M d m.+1 B < δ%:E)%E ->
  @current_support R h2 n (Full n) (hFull n) m
    (D - (@current_boundary R h2 n m (Full n) (hFull n) (image m.+1 B hb) - image m A ha)) `<=` ~` W ->
  @local_flat_current_near R h2 n m (Full n) (hFull n) W δ D.
Proof.
move=> hMass hOff.
have [hQA hMA] := @analytic_blowup_slab_projection_bounds m A hA ha.
have [hQB hMB] := @analytic_blowup_slab_projection_bounds m.+1 B hB hb.
exists (-image m A ha), (image m.+1 B hb).
split; first exact: (@subgroup_inv (C n m) _ _ _ (Rect n m)
  (@rectifiable_current_union_subgroup R h2 n m (Full n) (hFull n)) _ hQA).
split; first exact hQB.
split.
- rewrite current_mass_negate; exact: (le_lt_trans (leeD hMA hMB) hMass).
- have e (x y z : C n m) : x - (-y) - z = x - (z - y).
    by rewrite opprK opprB addrA.
  by rewrite e.
Qed.
End AnalyticBlowupSlabProjection.
