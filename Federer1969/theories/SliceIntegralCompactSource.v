(** Federer (1969), 4.3.9(3), p. 445, with 4.3.11, p. 448.
    On a compact retract, the fibres of an integral current lie
    almost everywhere in the union of the compact normal-mass
    sublevels in 4.2.17(2), p. 414. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzNeighbourhoodRetractUP
  CurrentSpaces NormalCurrentsUP CurrentNormalMass NormalCurrentFiniteMass FlatCurrentsUP FlatCurrentSpaces
  RectifiableCurrentBasic
  LinearSubspaceRepresentationUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentGroupSpaces AdditiveSubgroupRepresentationUP IntegralFlatCurrentMetric
  FlatCompactnessStatement FlatCompactnessTheorem EuclideanLebesgueDimensions
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionBasic
  MapSliceDefinition SlicePropertiesFlatSeparable SliceIntegralClasses
  SliceIntegralGaugeMaps SliceIntegralCompactMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralCompactSource.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d n k : nat.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full (smooth_compact_carrier K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation C p := (@current_space R h2 d Full hFull p).
Local Notation Int p := (@is_integral_current_supported_in R h2 d Full hFull p K).
Local Notation M := (@current_normal_mass R h2 d Full hFull k).
Local Notation G := (@integral_flat_current_metric R h2 d k Full hFull K).
Local Notation inc := (@integral_flat_current_inclusion R h2 d k Full hFull K).
Local Notation hG := (@integral_flat_current_group_laws R h2 d k Full hFull K).
Local Notation H := (real_norm_metric_space (@flat_current_norm_is_norm R h2 d k Full hFull K)).
Local Notation incH := (@flat_current_inclusion R h2 d k Full hFull K).
Local Notation hH := (@flat_current_space_laws R h2 d k Full hFull K).
Local Notation E := (@slice_integral_flat_inclusion_map R h2 d k Full hFull K).
Local Notation levels j := (@flat_compactness_integral_set R h2 d k K (j%:R)).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT Full f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Variable T : C (k+n).
Hypothesis hI : Int (k+n) T.
Let hTK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hI).
Let hT : @is_flat_current R h2 d (k+n) Full hFull T := ex_intro _ K hTK.
Local Notation Slice := (@map_slice R h2 d n k Full hFull f hf T hT).
Local Notation v := (@slice_flat_choice R h2 d n k Full hFull K f hf T hT).

(** Source for [slice_integral_source_compact_measurable]: combine
    4.3.6, p. 443, the ordinary flat slice map of 4.3.2(5),
    pp. 438–439, and the compact sublevels of 4.2.17(2), p. 414. *)
Theorem slice_integral_source_compact_measurable :
  exists u : YT -> G, is_measure_measurable_function Leb (partial_function_total u) /\
    measure_almost_everywhere Leb [set y | inc (u y) = Slice y /\ exists j, levels j (u y)].
Proof.
pose u (y : YT) := xget 0 [set z : G | inc z = Slice y].
have hInt := @slice_integral_supported R h2 d n Full hFull f hf K hRet k T hT hI.
have hC : measure_almost_everywhere Leb [set y | inc (u y) = Slice y /\ exists j, levels j (u y)].
  apply: (measure_almost_everywhere_mono hLeb _ hInt)=> y hy.
  have hR := integral_current_is_rectifiable_supported hy.
  have [z hz] := additive_subgroup_representation_full hG (rectifiable_current_is_integral_flat_supported hR).
  have eU : inc (u y) = Slice y := @xgetPex G 0 [set z : G | inc z = Slice y] (ex_intro _ z hz).
  split=> //.
  have hN := integral_current_normal_supported hy.
  have hF := @normal_current_finite_normal_mass R h2 d Full hFull k (Slice y) hN.1.
  pose a := fine (M (Slice y)).
  have h0 := @current_normal_mass_nonnegative R h2 d Full hFull k (Slice y).
  have ha : 0 <= a by rewrite /a fine_ge0.
  have hE : M (Slice y) = a%:E by rewrite /a fineK // (ge0_fin_numE h0).
  have hBound : a < (Num.bound a)%:R := archi_boundP ha.
  exists (Num.bound a); split; first by rewrite eU.
  by rewrite eU hE lee_fin; exact: ltW hBound.
have hV := @slice_flat_choice_value R h2 d n k Full hFull K f hf L hLeast T hTK hT.
have hE : measure_almost_everywhere Leb [set y | E (u y) = v y /\ exists j, levels j (u y)].
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hC hV)).
  move=> y [[eU hLevel] eV]; split=> //.
  apply: (subspace_representation_injective hH).
  by rewrite slice_integral_flat_inclusion_mapE eU eV.
exists u; split=> //.
have hLevels j : compact (levels j) := @federer_4_2_17_2 R h2 d k K j%:R hRet (ler0n R j).
have hMeas := @slice_flat_choice_measurable R h2 d n k Full hFull K f hf L hLeast T hTK hT hRet.
exact (@slice_compact_cover_lift_measurable R YT G H Leb hLeb E
  (@slice_integral_flat_inclusion_map_continuous R h2 d k Full hFull K)
  (@slice_integral_flat_inclusion_map_injective R h2 d k Full hFull K) [the countType of (nat : Type)]
  (fun j => levels j) hLevels u v hMeas hE).
Qed.
End SliceIntegralCompactSource.
