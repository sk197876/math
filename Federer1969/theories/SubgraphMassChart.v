(** Federer (1969), 4.5.9 (1), proof on p. 486: "From 4.1.25 and 3.2.3
    we see that ||S|| = H^n restricted im g".  First step: the localised
    image g~_#(E^n restricted (-r, r)^n) of SubgraphPushforwardImage is
    the 4.1.25 image of the compact summable field 1_(-r,r)^n e_1^...^e_n
    under the Lipschitzian map g~, hence it has the Hausdorff density
    action of 4.1.25, p. 383, with the full-fibre density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers CurrentSpaces FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed EuclideanCharacteristicCurrent
  CurrentOpenRestrictionIdentity OpenEuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions LipschitzUP LipschitzBasic HausdorffMeasure
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentDensityAction
  CurrentOpenDensityActionUP CharacteristicChartHausdorffAction
  PartialFunctionUP PartialFunctionExtensionUP MeasureUP MeasureAlmostUP
  CurrentBoundedCharacteristicFlat NormalTopSlab NormalTopSlabForm
  SubgraphGraphMap SubgraphLipschitzModification SubgraphBoxProduct
  SubgraphBoxTop SubgraphPushforwardImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassChart.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hFullX :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation W := (@compact_summable_multivector_space R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation ft r := (subgraph_lipschitz_modification f r).
Local Notation gt r := (subgraph_graph_map (ft r)).
Local Notation Push r hr := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n setT setT hFullZ hU (gt r) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hLip hr) (A r hr)
  (@subgraph_open_cube_flat R h2 n r hr)).
Local Notation Eta r := (fun xi : W => @CurrentAreaFibreDensity.value R h2 Z
  (n + 1) n (gt r) (@CurrentAreaNormalisedImage.value R n (n + 1) (gt r)
    (raw xi))).

(** Source for [subgraph_modification_metric_lipschitz]: g~ = g o pi_r
    (with f~ = f o pi_r) is Lipschitzian on all of R^n, as required of
    the map in 4.1.25, p. 383; Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail of the localisation). *)
Lemma subgraph_modification_metric_lipschitz r (hr : 0 < r) :
  @is_metric_lipschitz R IZ IX setT (gt r).
Proof.
have [L [hL hf]] := subgraph_lipschitz_modification_lipschitz hLip hr.
exact: (subgraph_graph_metric_lipschitz hL hf).
Qed.

(** Source for [subgraph_mass_chart_action]: "From 4.1.25 ... we see
    that ||S|| = H^n restricted im g", Federer 4.5.9, proof of (1),
    p. 486: the localised image g~_#(E^n restricted (-r, r)^n) is the
    4.1.25 image (p. 383) of the compact summable field
    xi = 1_(-r,r)^n e_1^...^e_n, so it equals the current
    [H^n, w] with w a total extension of the full-fibre density eta of
    4.1.25.  Supporting lemma (4.1.25 applied to the localisation). *)
Lemma subgraph_mass_chart_action r (hr : 0 < r) :
  exists xi : W,
    (forall u, raw xi u = @CharacteristicFunction.value R Z (Qo r) u *:
      top) /\
    exists w : X -> exterior_power X n,
      is_partial_function_total_extension (Eta r xi) w /\
      measure_almost_everywhere H
        [set y | partial_function_domain (Eta r xi) y] /\
      @is_open_current_density_action R h2 (n + 1) n setT hU H w
        (Push r hr).
Proof.
have hG := subgraph_modification_metric_lipschitz hr.
have [xi [hraw [w [hw [hae hact]]]]] := @characteristic_chart_hausdorff_action
  R h2 n (n + 1) (Qo r) (@subgraph_open_cube_measurable R n r hr)
  (@subgraph_open_cube_bounded R n r hr) (gt r) hG.
exists xi; split => //; exists w; split => //; split => //.
rewrite (Prop_irrelevance hU hFullX).
move: (subgraph_modification_graph_local hLip hr)
  (@subgraph_open_cube_flat R h2 n r hr).
have -> : A r hr = @euclidean_characteristic_current R h2 n (Qo r)
    (@subgraph_open_cube_measurable R n r hr).
  exact: current_open_restriction_identity.
move=> hL hF.
rewrite (Prop_irrelevance hL (@metric_lipschitz_is_local R EZ EX setT _ hG)).
rewrite (Prop_irrelevance hF (@current_bounded_characteristic_flat R h2 n
  (Qo r) (@subgraph_open_cube_measurable R n r hr)
  (@subgraph_open_cube_bounded R n r hr))).
exact: hact.
Qed.

End SubgraphMassChart.
