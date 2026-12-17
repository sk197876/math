(** Federer (1969), 4.3.6, p. 443: slices of integral,
    rectifiable and integral flat currents stay in the
    corresponding classes almost everywhere. For a fixed
    compact retract, the integral flat gauge has the
    integrated bound with the original Lipschitz constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentDegreeTransport
  CurrentLipschitzCompactImage FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentMonotone IntegralFlatSizeSealed
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  LipschitzUP LipschitzBasic LipschitzConstant LipschitzNeighbourhoodRetractUP
  OpenLocalLipschitzCompact CompactLipschitzRetractEnlargement
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralBounds PartialFunctionBasic
  MapSliceDefinition MapSliceImage SlicePropertiesFlat SliceEmptyTarget
  SliceIntegralAmbientInduction SliceIntegralOpenTransfer
  SliceIntegralRectifiableByMass SliceIntegralFlatPairs SliceIntegralFlatSize.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralClasses.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation CF d := (@current_space R h2 N Full hFull d).
Local Notation TrF d e h := (@current_degree_transport R h2 N Full hFull d e h).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatF d := (@is_flat_current R h2 N d Full hFull).
Local Notation Slice d T hT := (@map_slice R h2 N n d U hU f hf T hT).
Local Notation At d T hT y Z := (@is_map_slice_at R h2 N n d U hU f hf T hT y Z).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Retract K := (@is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K)).
Local Notation Rect d K := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation Int d K := (@is_integral_current_supported_in R h2 N U hU d K).
Local Notation IFlat d K := (@is_integral_flat_current_supported_in R h2 N U hU d K).

Section FixedCompact.
Variable K : smooth_compact_set hNX U.
Hypothesis hRet : Retract K.
Local Notation KF := (@current_compact_index_in_open R N U Full K (fun _ _ => Logic.I)).
Local Notation IntF d := (@is_integral_current_supported_in R h2 N Full hFull d KF).
Let hLipK := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U f (smooth_compact_carrier K) hU hf
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
Let L := metric_lipschitz_constant hLipK.
Let hLeast := metric_lipschitz_constant_specification hLipK.

(** Source for [slice_integral_supported]: Federer 4.3.6, p. 443,
    the integral-current clause with the original compact
    retract as the common index. *)
Lemma slice_integral_supported k (T : C (k+n)) (hT : Flat (k+n) T) :
  Int (k+n) K T -> measure_almost_everywhere Leb [set y | Int k K (Slice k T hT y)].
Proof.
apply: (@slice_integral_open_from_ambient R h2 N n k U hU K f hf T hT _ hRet).
have hAmbient j : forall (F : X -> R_n R j)
    (hF : @is_metric_lipschitz R XT (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j))) Full F)
    (Q : CF (k+j)) (hQ : FlatF (k+j) Q),
  @is_metric_lipschitz_neighbourhood_retract R XT Full (smooth_compact_carrier KF) ->
  IntF (k+j) Q -> measure_almost_everywhere (@euclidean_lebesgue_measure R j)
    [set y | IntF k (@map_slice R h2 N j k Full hFull F (metric_lipschitz_is_local hF) Q hQ y)].
  case: j=> [|j] F hF Q hQ hR hI; last first.
    exact: (@slice_integral_ambient_positive R h2 N KF hR j k F hF Q hQ hI).
  have hCast a b (h : a=b) (P : CF a) : IntF a P -> IntF b (TrF a b h P).
    by case: b /h.
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R 0)
    _ (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R 0)))=> y _.
  have hAt := @slice_empty_target_at R h2 N k Full hFull F
    (metric_lipschitz_is_local hF) Q hQ y.
  change (IntF k (@map_slice R h2 N 0 k Full hFull F
    (metric_lipschitz_is_local hF) Q hQ y)).
  by rewrite (map_slice_at_eq hAt); exact: (hCast _ _ (addn0 k) Q hI).
exact: hAmbient.
Qed.

(** Source for [slice_rectifiable_supported]: Federer 4.3.6,
    p. 443, the rectifiable-current clause with a common retract
    index and the defining slice limit from 4.3.1, p. 437. *)
Lemma slice_rectifiable_supported k (T : C (k+n)) (hT : Flat (k+n) T) :
  Rect (k+n) K T -> measure_almost_everywhere Leb [set y |
    At k T hT y (Slice k T hT y) /\ Rect k K (Slice k T hT y)].
Proof.
apply: (@slice_rectifiable_via_mass R h2 N n k U hU f hf K L hLeast T hT).
move=> Q hQ hI.
have hQK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hI).
have hAt := @federer_4_3_2_4 R h2 N n U hU f hf K L hLeast k Q hQK hQ.
have hQI := slice_integral_supported hQ hI.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAt hQI))=> y [[hy _] hIy].
by split; last exact: integral_current_is_rectifiable_supported hIy.
Qed.

(** Source for [slice_integral_flat_supported]: Federer 4.3.6, p. 443,
    the integral flat clause with a common retract index.
    Use the rectifiable clause for both terms of the decomposition. *)
Lemma slice_integral_flat_supported k (T : C (k+n)) (hT : Flat (k+n) T) :
  IFlat (k+n) K T -> measure_almost_everywhere Leb [set y | IFlat k K (Slice k T hT y)].
Proof.
exact: (@slice_integral_flat_from_rectifiable R h2 N n k U hU f hf K T hT
  (@slice_rectifiable_supported k) (@slice_rectifiable_supported k.+1)).
Qed.

(** Source for [federer_4_3_6_integral_flat_bound]: Federer 4.3.6, p. 443,
    the upper integral of the integral flat gauge is at most the
    original source gauge times Lip(f|K)^n. *)
Theorem federer_4_3_6_integral_flat_bound k (T : C (k+n))
    (hT : Flat (k+n) T) (hI : IFlat (k+n) K T) :
  (measure_upper_integral Leb (partial_function_total
    (@slice_integral_flat_slice_size R h2 N n k U hU f hf K T hT)) <=
    (L ^+ n * @IntegralFlatSize.value R h2 N (k+n) U hU K T hI)%:E)%E.
Proof.
exact: (@slice_integral_flat_upper_bound R h2 N n k U hU f hf K L hLeast
  (@slice_rectifiable_supported k) (@slice_rectifiable_supported k.+1) T hT hI).
Qed.
End FixedCompact.

(** Source for [federer_4_3_6]: all three asserted class memberships
    in Federer 4.3.6, p. 443. Each input class is the union over
    compact indices of 4.1.24, p. 381. Enlarge an input index to
    a compact Lipschitz neighbourhood retract, using 4.1.29, p. 387. *)
Theorem federer_4_3_6 k (T : C (k+n)) (hT : Flat (k+n) T) :
  [/\ @is_integral_current R h2 N U hU (k+n) T ->
      measure_almost_everywhere Leb [set y |
        @is_integral_current R h2 N U hU k (Slice k T hT y)],
    @is_rectifiable_current R h2 N U hU (k+n) T ->
      measure_almost_everywhere Leb [set y |
        @is_rectifiable_current R h2 N U hU k (Slice k T hT y)] &
    @is_integral_flat_current R h2 N U hU (k+n) T ->
      measure_almost_everywhere Leb [set y |
        @is_integral_flat_current R h2 N U hU k (Slice k T hT y)]].
Proof.
have hEnlarge (K : smooth_compact_set hNX U) :
    exists L : smooth_compact_set hNX U,
      (smooth_compact_carrier K `<=` smooth_compact_carrier L) /\ Retract L.
  have [L [hIn hRet]] := compact_lipschitz_retract_enlargement hU K.
  exists L; split; last exact: hRet.
  move=> x /hIn /(@norm_domain_interior_neighbourhood R X NX hNX _ x).1.
  exact: nbhs_singleton.
split.
- move=> [K hK].
  have [L [hKL hRet]] := hEnlarge K.
  have hL := @integral_current_compact_monotone R h2 N U hU K L hKL (k+n) T hK.
  have h := @slice_integral_supported L hRet k T hT hL.
  apply: (measure_almost_everywhere_mono hLeb _ h)=> y hy.
  by exists L.
- move=> [K hK].
  have [L [hKL hRet]] := hEnlarge K.
  have hL := @rectifiable_current_compact_monotone R h2 N U hU K L hKL (k+n) T hK.
  have h := @slice_rectifiable_supported L hRet k T hT hL.
  apply: (measure_almost_everywhere_mono hLeb _ h)=> y [_ hy].
  by exists L.
- move=> [K hK].
  have [L [hKL hRet]] := hEnlarge K.
  have hL := @integral_flat_current_compact_monotone R h2 N U hU K L hKL (k+n) T hK.
  have h := @slice_integral_flat_supported L hRet k T hT hL.
  apply: (measure_almost_everywhere_mono hLeb _ h)=> y hy.
  by exists L.
Qed.
End SliceIntegralClasses.
