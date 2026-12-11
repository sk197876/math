(** Federer (1969), 4.5.9 (1), proof on p. 486: "From 4.1.25 and 3.2.3
    we see that ||S|| = H^n restricted im g".  The variation of the
    localised image g~_#(E^n restricted (-r, r)^n) is H^n restricted
    g~(B(0, c)) with the density |eta|, where eta is the 4.1.25 fibre
    density (p. 383) and B(0, c) is a closed ball containing the cube;
    this uses the H^n-rectifiable carrier form of 4.1.28, p. 385. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers CurrentSpaces CurrentDomain
  CurrentCoefficientNorms FlatCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentFlatLipschitzPushforwardSealed
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel MetricClosedBalls EuclideanNormClosedBalls
  CompactLipschitzImageOrientation
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreDensitySummable
  CurrentOpenDensityActionUP CurrentOpenTotalDensityArithmetic
  CurrentTotalDensityCarrierAction RectifiableSetUP
  RectifiableCarrierPartialDensityVariation OpenSubspaceMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureDensityUP MeasureDensity SummableRealFunctionUP MeasureLpMembershipUP
  NormalTopSlab NormalTopSlabForm SubgraphGraphMap
  SubgraphLipschitzModification SubgraphBoxProduct SubgraphBoxAction
  SubgraphBoxTop SubgraphPushforwardImage SubgraphMassChart
  SubgraphMassFibre.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation VN := (@current_vector_mass R h2 (n + 1) n).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation W := (@compact_summable_multivector_space R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Kb r := (metric_closed_ball (0 : EZ) ((n%:R + 1) * r)).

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

(** Source for [subgraph_open_cube_closed_ball]: (-r, r)^n is contained
    in the closed ball B(0, (n + 1) r); used to choose a compact carrier
    of the localised image in Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_open_cube_closed_ball r : 0 < r -> Qo r `<=` Kb r.
Proof.
move=> hr y hy; rewrite /metric_closed_ball /= real_norm_metric_distanceE sub0r.
rewrite inner_normN; apply: subgraph_coordinate_norm_bound => [|k].
  exact: ltW.
by have := hy k; rewrite ler_norml => /andP [/ltW -> /ltW ->].
Qed.

(** Source for [subgraph_mass_carrier_measurable]: the compact set
    g~(B(0, (n + 1) r)) is H^n measurable (2.10.1, p. 169; 2.2.3, p. 60),
    Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_mass_carrier_measurable r (hr : 0 < r) :
  measure_measurable H (gt r @` Kb r).
Proof.
have hG := subgraph_modification_metric_lipschitz hLip hr.
have hc : continuous (gt r : IZ -> IX).
  exact: metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hG).
have hK := @euclidean_norm_closed_ball_compact R n 0 ((n%:R + 1) * r).
have hBc : compact ((gt r : IZ -> IX) @` Kb r).
  exact: continuous_compact (continuous_subspaceT hc) hK.
apply: (borel_regular_borel_measurable (@hausdorff_measure_is_measure R IX n)
  (@hausdorff_measure_borel_regular R IX n)).
exact: closed_borel_set (compact_closed (@metric_hausdorff R IX) hBc).
Qed.

(** Source for [subgraph_mass_chart_variation]: "From 4.1.25 ... we see
    that ||S|| = H^n restricted im g", Federer 4.5.9, proof of (1),
    p. 486, for the localised image: g~_#(E^n restricted (-r, r)^n) is
    representable by integration and its variation is
    H^n restricted g~(B(0, (n + 1) r)) with the density |w|, w a total
    extension of the 4.1.25 fibre density (p. 383), using the
    rectifiable-carrier form of 4.1.28, p. 385.  Supporting lemma. *)
Lemma subgraph_mass_chart_variation r (hr : 0 < r) :
  exists xi : W,
    (forall u, raw xi u = @CharacteristicFunction.value R Z (Qo r) u *:
      top) /\
    exists w : X -> exterior_power X n,
      is_partial_function_total_extension (Eta r xi) w /\
      measure_almost_everywhere H
        [set y | partial_function_domain (Eta r xi) y] /\
      exists hT : @is_integration_representable_current R h2 (n + 1) n
          setT hU (Push r hr),
        @NormalisedCurrent.measure R h2 (n + 1) n setT hU (Push r hr) hT =
        measure_with_density
          (@open_subspace_measure R X setT
            (measure_restrict H (gt r @` Kb r)))
          (real_total_integrand (fun y : UT => VN (w (set_val y)))).
Proof.
have [xi [hraw [w [hw [hae hact]]]]] := subgraph_mass_chart_action h2 hLip hr.
exists xi; split => //; exists w; split => //; split => //.
have hH := @hausdorff_measure_is_measure R IX n.
have hG := subgraph_modification_metric_lipschitz hLip hr.
have hK := @euclidean_norm_closed_ball_compact R n 0 ((n%:R + 1) * r).
have hB := subgraph_mass_carrier_measurable hr.
have hRect := @compact_lipschitz_image_measure_rectifiable R n (n + 1)
  (gt r) (Kb r) hG hK.
have hLp := @current_area_fibre_representative_lone R h2 n (n + 1) xi
  (gt r) hG w hw.
have hAway : measure_almost_everywhere H
    [set y | ~ (gt r @` Kb r) y -> w y = 0].
  apply: (measure_almost_everywhere_mono hH _ hae) => y hy hnB.
  apply: (@subgraph_fibre_density_zero R h2 n (ft r) (raw xi) (Qo r) hraw
    w y hw hy).
  by move=> [x hx ex]; apply: hnB; exists x => //;
    exact: subgraph_open_cube_closed_ball.
have [hRes hAct] := @current_total_density_carrier_action R h2 (n + 1) n
  H hH (gt r @` Kb r) hB w setT hU (Push r hr) hLp hAway hact.
have [g [hgw [_ [_ [hRep hMass]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 (n + 1) n setT hU
    (gt r @` Kb r) hB hRect (fun _ _ => Logic.I) _ (Push r hr) hRes hAct.
have egw : g = w by apply: funext => y; exact: hgw y (w y) erefl.
subst g.
have hT : @is_integration_representable_current R h2 (n + 1) n setT hU
    (Push r hr) := ex_intro _ _ (ex_intro _ _ hRep).
by exists hT; exact: hMass.
Qed.

End SubgraphMassVariation.
