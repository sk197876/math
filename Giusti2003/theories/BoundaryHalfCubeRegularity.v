(** Giusti (2003), section 10.2, p. 355. For a solution of (10.19)
    in a half-cube with flat zero boundary value, instantiate the
    constant-coefficient case of Theorem 10.5 on concentric smaller
    half-cubes. The finite normal and tangential derivative families
    retain their homogeneous equations on the smaller half-cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP HomSpaceNormTopology FiniteNormMetricPolish EuclideanOwnNormSeparable
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations NormOpenDomainLaws
  EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderLimit VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryHalfCube BoundaryRoundPatchMeasure BoundaryChartZeroTraceTest BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeRegularity.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation half := [set x : T | 0 < @coordinate_head R n x].
Variables (A : S_m H R^o 2) (M c r a : R).
Hypotheses (hM : 0 < M) (hc : 0 < c) (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation rad j := (a^+j*r).
Local Notation domain j := (cube (rad j)).
Local Notation P j := (half `&` (domain j)).
Local Notation TData j u F := (@giusti_10_5_homogeneous_trace_data R n k A (fun t => domain t) j u F).

Local Lemma giusti_10_5_concentric_half_cube_interior j x : P j x -> norm_domain_interior NX (P j) x.
Proof.
have hRad : 0 < rad j by rewrite mulr_gt0 ?exprn_gt0.
have eP := @giusti_10_20_full_cube_half R n (rad j) hRad.
by rewrite eP; exact: giusti_10_7_half_cube_interior.
Qed.

Local Notation W j i := (has_weak_derivative (@giusti_10_7_half_cube_interior R n (rad j)) (gt_one_coordinate_multiindex i)).

Theorem giusti_10_19_concentric_half_cube_regularity d t (u : X -> Y) (F : X -> H) :
  TData (0%N) u F ->
  let U := P (d+t)%N in
  let hU := @giusti_10_5_concentric_half_cube_interior (d+t)%N in
  exists (v z : seq 'I_n -> X -> Y) (G H0 : seq 'I_n -> X -> H),
    v [::]=u /\ G [::]=F /\
    (forall w, TData (size w) (v w) (G w)) /\
    (forall w s l, W (size w).+1 (lift ord0 s) (fun x => v w x l) (fun x => v (s::w) x l)) /\
    (forall w i l, W (size w) i (fun x => v w x l) (fun x => G w x (e i) l)) /\
    @giusti_10_5_homogeneous_normal_chain R n k U hU d t v G z H0 /\
    @giusti_10_5_homogeneous_normal_layer R n k U hU A d z H0.
Proof.
move=> hTrace U hU.
have hRad j : 0 < rad j by rewrite mulr_gt0 ?exprn_gt0.
have eRad j : rad j.+1=rad j*a by rewrite exprS; ring.
have hRadLT j : rad j.+1 < rad j by rewrite eRad -{2}[(rad j)]mulr1 (ltr_pM2l (hRad j)).
have ePatch j : P j = Q (rad j) := @giusti_10_20_full_cube_half R n (rad j) (hRad j).
pose cutoffs := ((X -> R^o) * (X -> Hom X R^o) * set T * R)%type.
pose valid j (p : cutoffs) :=
  let eta := p.1.1.1 in let J := p.1.1.2 in let K := p.1.2 in let L := p.2 in
  norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX NS setT eta J /\
  compact K /\ K `<=` domain j /\
  (forall x, P j.+1 x -> eta x = 1 /\ J x=0) /\
  (forall x, ~ K x -> eta x=0 /\ J x=0) /\
  (forall x, `|eta x| <= 1) /\ 0 <= L /\ (forall x y, `|J x y| <= L*NX y).
have hCut j : exists p, valid j p.
  have h := @giusti_10_20_half_cube_cutoff_with_full_support R n (rad j.+1) (rad j) (hRad j.+1) (hRadLT j).
  destruct h as (eta & J & K & L & hInf & hEta & hK & hKD & hP & hOff & hB & hL & hJ).
  exists (eta,J,K,L); rewrite /valid ePatch.
  exact (conj hInf (conj hEta (conj hK (conj hKD (conj hP (conj hOff (conj hB (conj hL hJ)))))))).
have [p hC] := choice hCut.
pose mass j := rad j*(2*rad j)^+n.
have hMass j : 0 <= mass j.
  have h2 : 0 <= (2:R) by rewrite ler0n.
  rewrite /mass.
  apply: mulr_ge0 (ltW (hRad j)) _.
  exact: exprn_ge0 _ (mulr_ge0 h2 (ltW (hRad j))).
have hMeasure j := @giusti_10_7_half_cube_volume R n (rad j) (hRad j).
have hMassE j : (measure_restrict Leb (P j)) setT=(mass j)%:E.
  by rewrite ePatch /measure_restrict setIT; exact: (hMeasure j).2.
have hMeas j : measure_measurable Leb (P j) by rewrite ePatch; exact: (hMeasure j).1.
have hSepH : is_separable_normed_space GH.
  have [d0 [b hb]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact: (@finite_norm_metric_separable R H NH GH d0 b hb).
have hInf j : norm_class_all_orders GX GS half (p j).1.1.1.
  have h := (hC j).1.
  move=> s; apply: (@norm_class_open_restriction R X R^o NX NS GX GS setT half _ s (fun _ _ => Logic.I)).
  - exact: (@giusti_8_5_flat_half_space_interior R n).
  exact: h s.
pose eta j := (p j).1.1.1.
pose J j := (p j).1.1.2.
pose K j := (p j).1.2.
pose L j := (p j).2.
have h := @giusti_10_5_homogeneous_regularities R n k (@giusti_10_3_half_space_measurable R n)
  (@euclidean_own_norm_separable R k) hSepH A M c hM hA hc hRank (fun j => domain j)
  (fun j => @giusti_10_20_full_cube_interior R n (rad j)) eta J K L
  (fun j => (hC j).2.1) hInf (fun j => (hC j).2.2.2.2.2.2.2.1)
  (fun j => (hC j).2.2.2.2.2.2.1) (fun j => (hC j).2.2.2.2.2.2.2.2)
  (fun j => (hC j).2.2.1) (fun j => (hC j).2.2.2.1)
  (fun j => (hC j).2.2.2.2.2.1) (fun j => (hC j).2.2.2.2.1)
  mass hMass hMassE hMeas d t u F hTrace.
destruct h as (v & z & G & H0 & ev & eG & hData & hPartial & hGrad & hChain & hLayer).
exists v,z,G,H0; split=> //; split=> //; split=> //.
have hQP j : Q (rad j) `<=` P j by rewrite ePatch; exact: subset_refl.
have hRestrict j i f g Hopen :
    @has_weak_derivative R m (P j) Hopen 1%N (gt_one_coordinate_multiindex i) f g -> W j i f g.
  exact: (@giusti_10_3_weak_derivative_restrict R m (Q (rad j)) (P j)
    (@giusti_10_7_half_cube_interior R n (rad j)) Hopen (@hQP j) 1%N (gt_one_coordinate_multiindex i) f g).
split; first by move=> w s l; exact: (hRestrict _ _ _ _ _ (@hPartial w s l)).
split; first by move=> w i l; exact: (hRestrict _ _ _ _ _ (@hGrad w i l)).
lazymatch type of hChain with
| @giusti_10_5_homogeneous_normal_chain _ _ _ _ ?hInterior _ _ _ _ _ _ =>
  have he : hU = hInterior := Prop_irrelevance _ _
end.
by rewrite he; split.
Qed.
End BoundaryHalfCubeRegularity.
