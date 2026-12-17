(** The locally flat slice in Federer (1969), 4.3.20, p. 461,
    is itself locally flat almost everywhere. Apply 4.3.2(4),
    pp. 438–439, to the countably many compact cutoffs in the
    construction of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic LipschitzUP
  OpenLocalLipschitzCompact LipschitzBasic LipschitzConstantSealed
  AlternatingZero CurrentSpaces CurrentEvaluation CurrentContraction CurrentScalarCutoffs
  CurrentSupportGeometry SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence
  FlatCurrentsUP FlatCurrentUnion FlatCurrentSmoothContraction
  MapSliceDefinition MapSliceLocalFlat SlicePropertiesFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceLocalFlatAlmost.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n d : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation C j := (@current_space R h2 N U hU j).
Local Notation DT j := (@current_test_space R h2 N U hU j).
Local Notation hE j := (@current_smooth_space_laws R h2 N U hU j).
Local Notation c j beta := (@current_contraction R h2 N 0 j U hU (smooth_test_inclusion (hE 0) beta)).
Local Notation Flat j := (@is_flat_current R h2 N j U hU).
Local Notation Loc j := (@is_locally_flat_current R h2 N j U hU).
Local Notation spt j := (@current_test_support R h2 N j U hU).
Local Notation ev j := (@current_test_value R h2 N U hU j).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hL := (@euclidean_lebesgue_is_measure R n).
Variable f : X N -> X n.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable T : C (d+n).
Hypothesis hT : Loc (d+n) T.
Local Notation Z := (@map_slice_local R h2 N n d U hU f hf T hT).
Local Notation Has y := (@is_map_slice_local_at R h2 N n d U hU f hf T hT y).
Local Notation SZ beta y := (@map_slice R h2 N n d U hU f hf (c (d+n) beta T) (hT beta) y).

(** Source for [slice_local_flat_almost]: the stated almost
    everywhere class of the slice in Federer 4.3.20, p. 461. *)
Theorem slice_local_flat_almost :
  measure_almost_everywhere L [set y : IT n | Has y (Z y) /\ Loc d (Z y)].
Proof.
have [Kx hKx] := @smooth_compact_exhaustion_exists R (X N) (NX N) (hNX N) N
  (@coordinate_basis R N) (@coordinate_basisP R N) U hU.
pose one0 := @zero_form R (X N) R^o 1.
have hCut i : exists gW : (DT 0 * set (X N))%type,
    forall x, smooth_compact_carrier (Kx i) x -> gW.2 x /\ ev 0 gW.1 x=one0.
  have [gamma [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 N U hU (Kx i).
  exists (gamma,W)=> x hx; exact: (conj (hKW x hx) (hOne x (hKW x hx))).
have [g hg] := choice hCut.
pose beta i := (g i).1.
have hAEi i : measure_almost_everywhere L [set y : IT n | Flat d (c d (beta i) (Z y)) \/
  ~Has y (Z y)].
  have [J hJ] := hT (beta i).
  have hLip := @norm_open_local_lipschitz_compact R (X N) (X n) (NX N) (NX n) (hNX N) (hNX n) U f
    (smooth_compact_carrier J) hU hf (smooth_compact_is_compact J) (smooth_compact_in_domain J).
  have h := @federer_4_3_2_4 R h2 N n U hU f hf J _ (LipschitzConstant.laws hLip) d
    (c (d+n) (beta i) T) hJ (hT (beta i)).
  apply: (measure_almost_everywhere_mono hL _ h)=> y [hSY hSF].
  case: (pselect (Has y (Z y)))=> hZ; last exact: or_intror hZ.
  have eZ := map_slice_at_unique (hZ (beta i)) hSY.
  left; rewrite eZ; by exists J.
have hAE := @federer_4_3_1_slice_locally_flat R h2 N n d U hU f hf T hT.
have hCount : measure_almost_everywhere L
  (\bigcap_(i in [set: nat]) [set y : IT n | Flat d (c d (beta i) (Z y)) \/ ~Has y (Z y)]).
  apply: (measure_almost_everywhere_countable hL (countableP _))=> i _; exact: hAEi.
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_and hL hAE hCount)).
move=> y [[hZ _] hGood]; split; first exact hZ.
move=> gamma.
have [K hK] := smooth_test_support_bound (hE 0%N) gamma.
have [i [V [_ [hKV hVK]]]] := smooth_compact_exhaustion_neighbourhood hKx K.
have hSub x : spt 0 gamma x -> smooth_compact_carrier (Kx i) x.
  move=> hx; exact: (hVK x (hKV x (hK x hx))).
have hPlateau x : smooth_compact_carrier (Kx i) x -> ev 0 (beta i) x = one0.
  by move=> hx; exact: (hg i x hx).2.
have eC := @map_slice_cutoff_contraction R h2 N U hU d (beta i) gamma
  (smooth_compact_carrier (Kx i)) (Z y) hPlateau hSub.
case: (hGood i Logic.I)=> [[J hJ]|hN]; last by case: (hN hZ).
rewrite -eC; exists J.
exact: (@flat_current_smooth_contraction_supported R h2 N 0 d U hU J
  (smooth_test_inclusion (hE 0%N) gamma) _ hJ).
Qed.
End SliceLocalFlatAlmost.
