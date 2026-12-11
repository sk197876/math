(** Federer (1969), 4.3.17(1), p. 457. Each weighted convex
    cell has the actual tangent model after the original
    class-one bi-Lipschitz diffeomorphism. The comparison with
    the open manifold patch is an ordinary support germ. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear AffineMaps GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormDiffeomorphismUP
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  EuclideanInjectiveRetraction FiniteCoordinates ExteriorGrading
  FiniteExteriorPowers ExteriorMaps
  EuclideanLinearJacobian LipschitzUP CurrentSpaces CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentSupportNegate CurrentCoefficientNorms
  CurrentProperSupport CurrentLipschitzPushforwardSealed FlatCurrentsUP
  CurrentIntegrationCriterion CurrentRepresentableLinear
  IntegralCurrentClassesUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentLocallyFlat
  SubmanifoldOrientationCurrentRepresentation
  NormDiffeomorphismSubmanifoldImage PolyhedralConvexCellDefinitions
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  NullLipschitzArea CurrentTangentStatement CurrentTangentPolyhedralCellInterior
  CurrentTangentPolyhedralCellGerm CurrentTangentAffineModel
  CurrentTangentAffineReparameterization CurrentTangentAffineOrientation
  CurrentTangentAffineLocalMeasure CurrentTangentDiffeomorphicPlane
  CurrentTangentDiffeomorphicChart CurrentTangentChartPatchCarrier
  CurrentTangentOrientedPatch CurrentTangentOrientedPatchLimit
  CurrentTangentWeightedSubmanifold CurrentTangentDiffeomorphicGerm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDiffeomorphicCell.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C := (@current_space R h2 n (Full n) (hFull n) m).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  (Full n) (hFull n)).
Local Notation Flat := (@is_locally_flat_current R h2 n m (Full n) (hFull n)).
Local Notation H := (@hausdorff_measure R (IT n) m).
Local Notation HN := (@hausdorff_measure R (XT n) m).
Local Notation V :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation Tangent Q hQ := (@current_has_original_tangent_limit R h2 n m Q
  hQ).
Hypothesis hmn : (m <= n)%N.
Variables (g h : X n -> X n).
Hypothesis hG : is_norm_diffeomorphism (hNX n) (hNX n)
  (Full n) (Full n) g h 1%N.
Variables (c d : R).
Hypotheses (hc : 0 < c) (hd : 0 < d).
Hypothesis hCL : forall x y, NX n (g x - g y) <= c * NX n (x-y).
Hypothesis hDL : forall x y, NX n (h x - h y) <= d * NX n (x-y).
Hypothesis hg : @is_locally_metric_lipschitz R (XT n) (XT n) (Full n) g.
Local Notation Im n := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Proper T := (@is_current_proper_on_support R h2 n n m
  (Full n) (hFull n) (Full n) T g (Im n)).
Hypothesis hP : forall T, Proper T.
Arguments hP : clear implicits.
Local Notation Push T hT := (@CurrentLipschitzPushforward.value R h2 n n m
  (Full n) (Full n) (hFull n) (hFull n) g (Im n) hg T hT (hP T%R)).

(** Source for [current_tangent_diffeomorphic_cell]:
    A positive-weight convex cell transported by the class-one ambient
    diffeomorphism has the tangent asserted in 4.3.17(1), p. 457, on its
    interior. *)
Theorem current_tangent_diffeomorphic_cell (S : C) (q : nat)
    (hS : Flat (q%:R *: S)) :
  (0 < q)%N -> @is_oriented_convex_cell R h2 n m S ->
  measure_almost_everywhere_on H (spt S) [set x : IT n |
    exists (Q : C) (hQ : Rep Q),
      ~ spt (Push (q%:R *: S) hS - Q) (g x) /\ Tangent Q hQ (g x)].
Proof.
move=> hq [W [hW [a [ha eS]]]].
pose i := @HomMap R (X m) (X n) (affine_linear_part a)
  (introT (asboolP _) (@affine_linear_part_linear R (X m) (X n) a ha)).
pose b := a 0.
pose f (x : X m) := b+i x.
pose F (x : X m) := g (f x).
have eF : a = f.
  apply: funext=> x; exact: (@affine_decomposition R (X m) (X n) a x).
have hH := @hausdorff_measure_is_measure R (IT n) m.
case: (pselect (injective i))=> hI; last first.
  have hNull : H (spt S) = 0%E.
    rewrite eS.
    exact: (@current_tangent_cell_singular_support_null R h2 n j W hW a ha hI).
  by apply: (measure_null_subset hH _ hNull)=> x [hx _].
have [k [_ hk]] := euclidean_injective_bounded_left_inverse hI.
pose U := f @` (Full m).
pose B := g @` U.
pose G (y : X n) := k (h y - b).
pose A := @current_tangent_affine_model R h2 n m i k hk b.
pose zeta (_ : set_type (U : set (XT n))) :=
  ((@euclidean_linear_jacobian R m n m i)^-1 *:
    exterior_power_map (hom_as_linear i) m
      (e_lambda (@coordinate_basis R m) (ord_tuple m)) : V).
have hU := @current_tangent_affine_plane_submanifold R n m i k hk b.
have hZ := @current_tangent_affine_plane_orientation R h2 n m i k hk b (ltn0Sn
  j).
have hAct := @current_tangent_affine_plane_orientation_action
  R h2 n m i k hk b hmn.
have hFin (K : set (XT n)) (hK : compact K) (_ : K `<=` Full n) :=
  @current_tangent_affine_plane_locally_finite R n m i k hk b hmn K hK.
have hAF := @submanifold_orientation_current_locally_flat R h2 n m
  (Full n) (hFull n) U zeta A (subsetT _) hU hFin hZ hAct.
pose M := Push A hAF.
have [chi [hChi [hM hModels]]] := @current_tangent_diffeomorphic_plane
  R h2 j n hmn g h hG i k hk b c d hc hd hCL hDL hg hAF (hP A).
have hB := @norm_diffeomorphism_submanifold_image R n m
  (Full n) (Full n) U g h hG (subsetT _) hU.
have eB : B = F @` (Full m).
  apply/seteqP; split=> y.
  - move=> [z [x _ <-] <-]; by exists x.
  move=> [x _ <-]; exists (f x); [by exists x|reflexivity].
have [hCancel hCont] := @current_tangent_diffeomorphic_chart_left_inverse
  R n m g h hG i k hk b.
have [l [u [_ hu hBounds]]] := @current_tangent_diffeomorphic_chart_bounds
  R n m g h hG i k hk b c d hc hd hCL hDL.
have hL : @is_metric_lipschitz_bound R (IT m) (IT n) setT F u.
  split; first exact: ltW hu.
  move=> x y _ _; rewrite !inner_metric_distanceE.
  exact: (andP (hBounds x y)).2.
pose Int := norm_domain_interior (NX m) W.
pose O := G @^-1` Int.
pose B0 := B `&` O.
have hB' : @is_euclidean_submanifold R n m 1 (F @` (Full m)) by rewrite -eB.
have [ho e0 hB0 hRect [hMeas hNull]] := @current_tangent_chart_patch_carrier
  R n j W hW F G hCancel hCont u hL hB'.
rewrite -eB -/O -/B0 in e0 hB0 hRect hMeas hNull.
pose eta := @submanifold_orientation_restriction R h2 n m B O chi.
have hEta := @submanifold_orientation_restriction_laws R h2 n m B O chi ho hChi.
have hBound (K : set (XT n)) (_ : compact K) (_ : K `<=` Full n) :
    (HN (B0 `&` K) < +oo)%E.
  rewrite inner_own_norm_hausdorff.
  exact: le_lt_trans (@measure_mono R (IT n) H hH (B0 `&` K) B0
    (fun _ hx => hx.1)) hRect.2.
pose Q0 := @SubmanifoldOrientationCurrent.value R h2 n m (Full n) (hFull n)
  B0 eta (subsetT _) hB0 hBound hEta.
have hQ0 := @SubmanifoldOrientationCurrent.laws R h2 n m (Full n) (hFull n)
  B0 eta (subsetT _) hB0 hBound hEta.
have hQ0R := @submanifold_orientation_integration_representable R h2 n m
  (Full n) (hFull n) B0 eta (subsetT _) hB0 hBound hEta Q0 hQ0.
pose Q := q%:R *: Q0.
have hQR : Rep Q.
  change (Rep ((q%:R : R) *: Q0)).
  rewrite -[((q%:R : R) *: Q0)]addr0.
  exact: (@represented_current_linear R h2 n m (Full n) (hFull n) (q%:R)
    Q0 0 hQ0R (@represented_current_zero R h2 n m (Full n) (hFull n))).
have hFields (y : set_type (B : set (XT n))) (z : set_type (B0 : set (XT n))) :
    set_val y = set_val z -> chi y = eta z.
  move=> e.
  have eSub : y = @submanifold_orientation_patch_inclusion R n B O z.
    apply: val_inj; exact e.
  by rewrite {1}eSub.
have hMod0 := @current_tangent_oriented_patch_limit R h2 n m B O M Q0 chi eta
  hB hB0 hChi hEta hM hQ0 ho hFields hModels.
have hGood := @current_tangent_weighted_submanifold_almost R h2 n m B0 eta
  Q0 hQ0R hB0 hEta hQ0 q hq hQR hRect hMeas hMod0.
pose Z := ((F @` W) `\` B0) `|` (B0 `\` Tangent Q hQR).
have hZ0 : H Z = 0%E := measure_null_union hH hNull hGood.
have hLInv : @is_metric_lipschitz_bound R (IT n) (IT n) setT h d.
  split; first exact: ltW hd.
  by move=> x y _ _; rewrite !inner_metric_distanceE; exact: hDL.
have hExceptional := @null_hausdorff_lipschitz_image R (IT n) (IT n) h d m
  Z hLInv hZ0.
apply: (@measure_null_subset R (IT n) H hH _ (h @` Z) _ hExceptional)=>
  x [hx hNot].
apply: contrapT => hOut; apply: hNot.
have hxF : (a @` W) x.
  rewrite eS in hx.
  exact: (@current_tangent_cell_affine_support R h2 n j W hW a ha x hx).
have [w hw eW] := hxF.
have hy : (F @` W) (g x).
  exists w; first exact hw.
  by rewrite /F -eF eW.
have hy0 : B0 (g x).
  apply: contrapT=> hNo; apply: hOut; exists (g x); first by left; split.
  exact: (@norm_diffeomorphism_left_inverse R (X n) (X n) (NX n) (NX n)
    (hNX n) (hNX n) (Full n) (Full n) g h 1 hG x Logic.I).
have hLim : Tangent Q hQR (g x).
  apply: contrapT=> hNo; apply: hOut; exists (g x); first by right; split.
  exact: (@norm_diffeomorphism_left_inverse R (X n) (X n) (NX n) (NX n)
    (hNX n) (hNX n) (Full n) (Full n) g h 1 hG x Logic.I).
have hInt : Int w.
  rewrite e0 in hy0; have [v hv hV] := hy0.
  have he : F v = F w by rewrite hV /F -eF eW.
  by rewrite -(@can_inj _ _ F G hCancel v w he).
have hSG : ~ spt (S-A) x.
  have eA z : a z = a w + i (z-w).
    have hAdd : i w + i (z-w) = i z.
      by rewrite (linB (hom_linear i)) (addrC (i w)) subrK.
    by rewrite eF /f -addrA hAdd.
  have hGermA := @current_tangent_polyhedral_cell_germ R h2 n m W hW a ha w
    i k hk hInt eA.
  rewrite -eS eW in hGermA.
  have eM : @current_tangent_affine_model R h2 n m i k hk x = A.
    rewrite -eW eF /f; exact: current_tangent_affine_recenter_parameter.
  by rewrite eM in hGermA.
have hRAF := @current_tangent_image_scale_flat R h2 n m (q%:R : R) A hAF.
have hSGq := @current_tangent_scale_germ R h2 n m (q%:R) S A x hSG.
have hInj : injective g.
  exact: (can_inj (fun x => @norm_diffeomorphism_left_inverse R (X n) (X n)
    (NX n) (NX n) (hNX n) (hNX n) (Full n) (Full n) g h 1 hG x Logic.I)).
have hImage := @current_tangent_diffeomorphic_germ R h2 n m g hg hP
  (q%:R *: S) (q%:R *: A) hS hRAF x hInj hSGq.
rewrite (@current_tangent_image_scale R h2 n m g hg hP _ A hAF hRAF) -/M in
  hImage.
have hQG := @current_tangent_oriented_patch_germ R h2 n m B O M Q0 chi eta
  hB hB0 hChi hEta hM hQ0 ho hFields.
have hMQ := @current_tangent_scale_germ R h2 n m (q%:R) M Q0 (g x)
  (fun hSpt => hQG _ hSpt hy0.2).
exists Q,hQR; split; last exact hLim.
have eD : Push (q%:R *: S) hS - Q =
    1 *: (Push (q%:R *: S) hS - q%:R *: M) + (q%:R *: M-Q).
  by rewrite scale1r addrA subrK.
rewrite eD=> hBad.
case: (@current_support_linear_union R h2 n m (Full n) (hFull n) 1 _ _ _ hBad).
- exact: hImage.
exact: hMQ.
Qed.
End CurrentTangentDiffeomorphicCell.
