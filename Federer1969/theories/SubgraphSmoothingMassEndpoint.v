(** Federer (1969), 4.5.9 (4) and (11), pp. 482 and 488. The weak
    limit of the smoothed subgraph boundaries is representable, its
    projected variation satisfies the mass bound, and the original
    signed subgraph boundary is locally integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  EuclideanLebesgueDimensions MeasurePushforward RadonCompactScalarIntegral
  CompactSupportFunctionUP FunctionLatticeUP IntegralCurrentClassesUP
  NormalCurrentsUP NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphSmoothingFunction
  SubgraphSmoothingSequence SubgraphSmoothingWeakBoundary
  SubgraphSmoothingBoundaryVariation SubgraphSmoothingProjectedMass
  SubgraphBoundaryLocallyIntegral SubgraphZeroProjectedMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphEleven.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation repS :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation hyp := (@subgraph_current_hypotheses R h2 n).
Local Notation varB T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hT).
Local Notation varS f hSf :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU (S f) hSf).
Local Notation Fb Q hQ := (@radon_positive_compact_integral R EZ
  (varB Q hQ) (@current_open_ambient_variation_measure R h2 n d setT hV
    (bd Q) hQ) (@subgraph_base_variation_radon R h2 n d (bd Q) hQ)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R EZ)).

(** Source for [federer_4_5_9_11_positive]: the projected variation
    inequality of Federer 4.5.9 (11), p. 482, proved on p. 488 via
    regularisation. The representability of S is part of the proof.
    The conclusions use the actual ambient variation on every set. *)
Theorem federer_4_5_9_11_positive (f : Z -> R) (T : C) (hB : repB (bd T)) :
  hyp T f -> exists hS : repS (S f), forall B : set EZ,
    (measure_pushforward p (varS f hS) B <= Leb B + varB T hB B)%E.
Proof.
move=> hHyp; have [hf hRes hNorm] := hHyp.
have [u hUSeq] := @subgraph_smoothing_sequence_exists R h2 n f T hRes.
pose Ti := fun i => smooth T (e i).
have hTi i := @subgraph_smoothing_boundary_representable R h2 d T (e i)
  (@subgraph_smoothing_scale_positive R i).
have hWeak := @subgraph_smoothed_boundary_weak_limit R h2 n f T u hHyp.
have hW := hWeak (fun i => let: And3 _ _ hM := hUSeq i in hM)
  (fun i => let: And3 hT _ _ := hUSeq i in hT).
apply: (@subgraph_projected_mass_weak_limit R h2 d f u T Ti hB hTi)
  => [i|i| |h hH eps hEps]; first by have [_ hLi _] := hUSeq i.
- by have [hT _ _] := hUSeq i.
- exact: hW.
- have [r [hr hR]] := @subgraph_smoothing_boundary_weak_variation
    R h2 d T hB h hH eps hEps.
  have [N hN] := @subgraph_smoothing_scale_limit R r hr.
  exists N => i hi.
  exact: (hR (e i) (@subgraph_smoothing_scale_positive R i) (hN i hi) (hTi i)).
Qed.

End SubgraphEleven.

(** Source for [federer_4_5_9_4]: S is locally integral in Federer
    4.5.9 (4), p. 482. Representability follows from the smoothing
    argument of p. 488 in positive dimension and from (1) in degree
    zero. Apply the local integral-flat criterion of 4.2.27. *)
Theorem federer_4_5_9_4 (R : realType) (h2 : (1 + 1 : R) != 0) n
    (f : R_n R n -> R)
    (T : @current_space R h2 n setT (@normal_top_base_interior R n) n) :
  @subgraph_current_hypotheses R h2 n T f ->
  @is_locally_integral_current R h2 (n + 1) setT
    (@normal_top_whole_interior R n) n (@subgraph_current_boundary R h2 n f).
Proof.
case: n f T => [|d] f T hHyp.
  have [hS _] := @subgraph_zero_projected_mass R h2 f.
  exact: (@subgraph_boundary_locally_integral R h2 0 f hS).
have [_ _ hN] := hHyp.
have [hS _] := @federer_4_5_9_11_positive R h2 d f T hN.2 hHyp.
exact: (@subgraph_boundary_locally_integral R h2 d.+1 f hS).
Qed.
