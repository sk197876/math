(** Federer (1969), 4.3.6, p. 443: for an integral flat decomposition
    of T, slice its two rectifiable terms and commute slicing with
    the boundary, retaining the sign of 4.3.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary FlatCurrentsUP LipschitzUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentNegate
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MapSliceDefinition MapSliceImage MapSliceSliceLaws SlicePropertiesFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralFlatPairs.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation IFlat d := (@is_integral_flat_current_supported_in R h2 N U hU d K).
Local Notation bd d := (@current_boundary R h2 N d U hU).
Local Notation Slice d T hT y := (@map_slice R h2 N n d U hU f hLocal T hT y).
Local Notation At d T hT y Z := (@is_map_slice_at R h2 N n d U hU f hLocal T hT y Z).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_integral_flat_pair_formula]: the decomposition
    of the slice in Federer 4.3.6, p. 443, from slicing linearity and
    the boundary formula in 4.3.1, p. 437. Supporting lemma. *)
Theorem slice_integral_flat_pair_formula (A T : C (k + n))
    (B : C (k.+1 + n)) (hA : Flat (k + n) A) (hT : Flat (k + n) T)
    (hB : Flat (k.+1 + n) B) :
  T = A + bd (k + n) B ->
  measure_almost_everywhere Leb [set y |
    At k A hA y (Slice k A hA y) /\ Rect k (Slice k A hA y)] ->
  measure_almost_everywhere Leb [set y |
    At k.+1 B hB y (Slice k.+1 B hB y) /\ Rect k.+1 (Slice k.+1 B hB y)] ->
  measure_almost_everywhere Leb [set y |
    [/\ At k T hT y (Slice k T hT y),
        Rect k (Slice k A hA y),
        Rect k.+1 ((-1) ^+ n *: Slice k.+1 B hB y) &
        Slice k T hT y =
          Slice k A hA y + bd k ((-1) ^+ n *: Slice k.+1 B hB y)]].
Proof.
move=> hSum hAae hBae.
have hBd := @map_slice_boundary_flat R h2 N n k U hU B hB.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAae hBae)).
move=> y [[hAs hAr] [hBs hBr]].
have hBW := (@federer_4_3_1_slice_boundary R h2 N n U hU f hLocal k
  B hB hBd y (Slice k.+1 B hB y) hBs).1.
have hEq : T = 1 *: A + bd (k + n) B by rewrite scale1r.
have hAt := @slice_at_linear R h2 N n U hU f hLocal k 1
  A (bd (k + n) B) T hA hBd hT y (Slice k A hA y) _ hEq hAs hBW.
rewrite scale1r in hAt.
have hReindex : forall p, Rect k.+1 ((-1) ^+ p *: Slice k.+1 B hB y).
  elim=> [|p hp]; first by rewrite expr0 scale1r.
  rewrite exprS -scalerA scaleN1r.
  exact: rectifiable_current_negate hp.
split.
- by rewrite (map_slice_at_eq hAt).
- exact: hAr.
- exact: hReindex.
- rewrite (map_slice_at_eq hAt).
  by rewrite (linZ (hom_linear (bd k))).
Qed.

(** Source for [slice_integral_flat_from_rectifiable]: the integral flat
    clause of Federer 4.3.6, p. 443, follows from the rectifiable clause
    in the two degrees of a decomposition. Supporting implication. *)
Lemma slice_integral_flat_from_rectifiable (T : C (k + n)) (hT : Flat (k + n) T) :
  (forall (A : C (k + n)) (hA : Flat (k + n) A), Rect (k + n) A ->
    measure_almost_everywhere Leb [set y |
      At k A hA y (Slice k A hA y) /\ Rect k (Slice k A hA y)]) ->
  (forall (B : C (k.+1 + n)) (hB : Flat (k.+1 + n) B), Rect (k.+1 + n) B ->
    measure_almost_everywhere Leb [set y |
      At k.+1 B hB y (Slice k.+1 B hB y) /\ Rect k.+1 (Slice k.+1 B hB y)]) ->
  IFlat (k + n) T ->
  measure_almost_everywhere Leb [set y | IFlat k (Slice k T hT y)].
Proof.
move=> hLower hHigher [A [B [hA [hB hTsum]]]].
have hAflat := (@rectifiable_current_is_flat_finite_mass
  R h2 N (k + n) U hU A (ex_intro _ K hA)).1.
have hBflat := (@rectifiable_current_is_flat_finite_mass
  R h2 N (k.+1 + n) U hU B (ex_intro _ K hB)).1.
have hPair := @slice_integral_flat_pair_formula A T B hAflat hT hBflat
  hTsum (hLower A hAflat hA) (hHigher B hBflat hB).
apply: (measure_almost_everywhere_mono hLeb _ hPair).
move=> y [_ hR hS hEq].
by exists (Slice k A hAflat y), ((-1) ^+ n *: Slice k.+1 B hBflat y).
Qed.
End SliceIntegralFlatPairs.
