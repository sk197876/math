(** Giusti (2003), section 10.2, equation (10.21). Sum the
    squared Hilbert lengths of the actual weak derivatives of
    the gradient over the multiindices of a fixed order. The
    gradient on the right is the starting field for (10.22). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP EllipticFiniteTestIntegrals
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomials.
From GT2001 Require Import WeakDerivative.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryCaccioppoliIteration BoundaryHomogeneousNormalLayers.
From Giusti2003 Require Import BoundaryHalfCubeAllDerivativeEnergy BoundaryNormalPartialChain.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySummedDerivativeEnergy.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Variables (A : S_m H R^o 2) (M c a : R).
Hypotheses (hM : 0 < M) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation rad r j := (a^+j*r).
Local Notation TD0 r u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (rad r j)) 0%N u F).
Local Notation coeffCount := (((n * k + n * m * k)%N)%:R : R).
Local Notation normalCoeff := (c^-1*(k%:R*(coeffCount*M))).
Local Notation Cn := ((2*normalCoeff^+2+1)*n%:R).
Local Notation normalOrder alpha := (symmetric_multi_head (symmetric_indices_unbound alpha)).
Local Notation tangentWord alpha := (rev (symmetric_monomial_word (@id 'I_n)
  (symmetric_multi_tail (symmetric_indices_unbound alpha)))).
Local Notation sq F := (fun x : X => (NH (F x))^+2).

Theorem giusti_10_21_half_cube_multiindex_energy :
  exists Ct, 0 <= Ct /\ forall r : R, 0 < r ->
    forall (u : X -> Y) (F : X -> H) b0 q, (0 < q)%N ->
    TD0 r u F -> I (Q r) (sq F) b0 ->
    let U := Q (rad r q.+1) in
    let hU := @giusti_10_7_half_cube_interior R n (rad r q.+1) in
    exists (Z : symmetric_indices m q -> X -> H) b,
      (forall alpha i j, has_weak_derivative hU alpha (coord F i j) (coord (Z alpha) i j)) /\
      I U (fun x => \sum_(alpha : symmetric_indices m q) (NH (Z alpha x))^+2) b /\
      b <= (\sum_(alpha : symmetric_indices m q) Cn^+(normalOrder alpha)) *
        ((@giusti_10_21_caccioppoli_constant R a Ct q/(rad r 1%N)^+(2*q))*b0).
Proof.
have [Ct [hCt hEstimate]] := @giusti_10_21_concentric_all_gradient_energy R n k A M c a hM hc ha ha1 hA hRank.
exists Ct; split=> // r hr u F b0 q hq h0 hb0 U hU.
pose energy := (@giusti_10_21_caccioppoli_constant R a Ct q/(rad r 1%N)^+(2*q))*b0.
have hEntry (alpha : symmetric_indices m q) : exists (G : X -> H) b,
    (forall i j, has_weak_derivative hU alpha (coord F i j) (coord G i j)) /\
    I U (sq G) b /\ b <= Cn^+(normalOrder alpha)*energy.
  pose w := tangentWord alpha.
  pose t := normalOrder alpha.
  have [eN _] := @giusti_10_21_split_coordinate_monomial R n q alpha.
  change ((size w+t)%N=q) in eN.
  have h := @hEstimate r hr u F b0 (size w) t h0 hb0.
  rewrite eN in h.
  have [v [z [V [Z [_ [eF [_ [hV [hChain [hZ hB]]]]]]]]]] := h.
  have [b [hb hLe]] := hB w (leqnn _).
  exists (Z w),b; split.
  - rewrite -eF.
    apply: (@giusti_10_21_actual_gradient_multiindex R n k U hU A q alpha v z V Z hq).
    + by rewrite eN.
    + exact: hChain.
    exact: hZ.
  split=> //.
  by move: hLe; rewrite ?eN.
have [Z hZ] := choice hEntry.
have [b hb] := choice hZ.
exists Z,(\sum_alpha b alpha); split; first by move=> alpha; exact: (hb alpha).1.
split.
- exact: (@elliptic_finite_test_integrals_sum R E (mu U) (hm U)
    [the finType of symmetric_indices m q] _ _ (fun alpha => (hb alpha).2.1)).
rewrite mulr_suml; apply: ler_sum=> alpha _.
exact: (hb alpha).2.2.
Qed.
End BoundarySummedDerivativeEnergy.
