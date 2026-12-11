(** Federer (1969), 4.5.9, p. 488. The local volume of the symmetric
    difference of the subgraphs controls each compact top test. Apply
    that estimate to the exterior derivative of a boundary test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerNorm
  InnerMetric HilbertFormCompactness EuclideanInnerProduct
  EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext IsotropyGroupTopology
  CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentSupportGeometry CurrentTestSupportValueZero
  CurrentTestExteriorDerivative CurrentDegreeTransport CurrentPointEvaluation
  CurrentMassTestBound CurrentWeakSequenceLimit
  CurrentOpenAmbientVariationSealed
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP SmoothTestSpaces SmoothTestEvaluation
  MeasureUP MeasureBasic MeasureRestriction BorelRegularMeasureUP
  RadonBorelRegularity TopologicalBorel MeasureFiniteCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MapSliceBoundaryVariation NormalTopSlab NormalTopSlabForm NormalTopStatement
  SubgraphCurrentHead SubgraphCurrentRegionBorel SubgraphCurrentBoundary
  SubgraphCharacteristicDifferenceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoundaryWeakLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation m := (n + 1)%N.
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R m))).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation U := (@current_domain R m setT).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation D d := (@current_test_space R h2 m setT hU d).
Local Notation val d := (@current_value R h2 m setT hU d).
Local Notation tv d := (@current_test_value R h2 m setT hU d).
Local Notation AN d := (@current_form_comass R h2 m d).
Local Notation G := (@subgraph_current_region R n).
Local Notation T := (@subgraph_current_region_current R h2 n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation volume f k K :=
  (Leb (((G f `\` G k) `|` (G k `\` G f)) `&` (p @^-1` K))).

(** Source for [subgraph_top_test_volume_control]: the volume equality
    on Federer 4.5.9, p. 488, bounds each original top test within its
    compact projected support. The test comass has a fixed positive
    bound, with zero test values outside the inverse image. *)
Lemma subgraph_top_test_volume_control (phi : D m) :
  exists K : set Z, compact K /\ exists a : R, 0 < a /\
    forall (f k : Z -> R) b, (volume f k K < b%:E)%E ->
      `|val m (T f) phi - val m (T k) phi| < a * b.
Proof.
pose P := fun x : XT => (p x : Z).
have hP : continuous P.
  move=> x; exact: (@continuous_comp XT XI Z (fun y : XT => (y : XI)) p x
    (@euclidean_distribution_norm_to_inner R m x)
    (@subgraph_current_projection_continuous R n (x : XI))).
pose J := @current_test_support R h2 m m setT hU phi.
have hJ : @compact XT J.
  exact: (smooth_test_support_compact
    (@current_smooth_space_laws R h2 m setT hU m) phi).
pose K := P @` J.
have hK : compact K := continuous_compact (continuous_subspaceT hP) hJ.
have [a [ha hPhi]] := @current_test_positive_comass_bound R h2 m m setT hU phi.
exists K; split=> //; exists a; split=> // f k b hVol.
pose Q := T f - T k.
have [hQ eQ] := @subgraph_region_difference_variation R h2 n f k.
pose mu := @NormalisedCurrent.measure R h2 m m setT hU Q hQ.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 m m setT hU Q hQ).
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose B := P @^-1` K.
pose A := (fun x : U => P (set_val x)) @^-1` K.
have hPU : continuous (fun x : U => P (set_val x)).
  move=> x; exact: (@continuous_comp U XT Z set_val P x
    (@set_type_val_continuous XT setT x) (hP (set_val x))).
have hAclosed : closed A.
  exact: ((@continuous_closedP U Z _).1 hPU K
    (compact_closed (@metric_hausdorff R Z) hK)).
have hA : measure_measurable mu A.
  exact: (borel_regular_borel_measurable hm (radon_borel_regular hm hr)
    (closed_borel_set hAclosed)).
have eA := @CurrentOpenAmbientVariation.laws R h2 m m setT hU Q hQ B.
rewrite eQ in eA.
have eVol : mu A = volume f k K by exact: esym eA.
have hFin : (mu A < +oo)%E by rewrite eVol; exact: lt_trans hVol (ltry b).
have eMass : mu A = (fine (mu A))%:E.
  by rewrite fineK // ge0_fin_numE //; exact: measure_nonnegative hm A.
pose chi := @CharacteristicFunction.value R U A.
have hChi := @CharacteristicFunction.laws R U A.
have hI := @measure_positive_characteristic_integral R U mu hm A chi a
  hChi hA ha.
rewrite eMass -EFinM in hI.
have hPoint (x : U) : AN m (tv m phi (set_val x)) <= a * chi x.
  case: (pselect (A x)) => hx.
    rewrite /chi (characteristic_on_set hChi hx) mulr1.
    exact: hPhi _ (set_valP x).
  have hJB : J `<=` B by move=> y hy; exists y.
  have hZero := @current_test_value_outside_support_bound R h2 m m
    setT hU phi B hJB (set_val x) hx.
  by rewrite hZero /chi (characteristic_off_set hChi hx) mulr0
    (real_seminorm_zero (@current_form_comass_real_norm R h2 m m).1).
have hBound := @map_slice_represented_value_bound R h2 m setT hU m
  Q hQ phi (fun x => a * chi x) _ hI (fun x _ => hPoint x).
have hBt : fine (mu A) < b.
  by rewrite -lte_fin -eMass eVol.
pose E := @current_point_evaluation R h2 m m setT hU phi.
have eTest : val m Q phi = val m (T f) phi - val m (T k) phi.
  change (E (T f - T k) = E (T f) - E (T k)).
  exact: (linB (hom_linear E) (T f) (T k)).
rewrite -eTest; apply: (le_lt_trans hBound).
by rewrite (ltr_pM2l ha).
Qed.

(** Source for [subgraph_boundary_weak_limit]: S_i converges to S
    weakly in the proof of Federer 4.5.9, p. 488. Test the original
    top currents against the exterior derivative and use the exact
    signed boundary action of 4.5.9, p. 482. *)
Theorem subgraph_boundary_weak_limit (f : Z -> R) (u : nat -> Z -> R) :
  (forall K : set Z, compact K -> forall eps : R, 0 < eps ->
    exists N : nat, forall i, (N <= i)%N -> (volume (u i) f K < eps%:E)%E) ->
  @is_current_weak_sequence_limit R h2 m n setT hU (fun i => S (u i)) (S f).
Proof.
move=> hLimit phi eps hEps.
pose dPhi := @current_test_degree_transport R h2 m setT hU n.+1 m
  (esym (addn1 n)) (@current_test_exterior_derivative R h2 m n setT hU phi).
have [K [hK [a [ha hBound]]]] := subgraph_top_test_volume_control dPhi.
have hSmall : 0 < eps / a := divr_gt0 hEps ha.
have [N hN] := hLimit K hK (eps / a) hSmall.
exists N => i hi.
have hTest := hBound (u i) f (eps / a) (hN i hi).
rewrite mulrCA (mulfV (lt0r_neq0 ha)) mulr1 in hTest.
rewrite !subgraph_current_boundary_value -/dPhi -mulrBr
  normrM normrX normrN1 expr1n mul1r.
exact: hTest.
Qed.

End SubgraphBoundaryWeakLimit.
