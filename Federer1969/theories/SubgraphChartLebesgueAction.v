(** Federer (1969), 4.5.9 (1), proof on pp. 486–487. The compact chart
    pushforward acts by the Lebesgue integral of the image of the cube's
    characteristic top-vector field under the graph differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  CurrentSpaces CurrentDomain CurrentFlatLipschitzPushforwardSealed
  OpenEuclideanCharacteristicCurrent EuclideanCharacteristicCurrent
  CurrentOpenRestrictionIdentity EuclideanLebesgueDimensions
  CurrentBoundedCharacteristicCurrent CompactSummableMultivectors
  CompactSummableMultivectorAmbient CurrentLipschitzLebesgueAction
  CurrentLipschitzLebesgueActionDensity CurrentLipschitzLebesgueActionIntegrand
  CharacteristicFunctionSealed MeasureIntegralUP LipschitzUP LipschitzBasic
  NormalTopSlab NormalTopSlabForm SubgraphGraphMap
  SubgraphLipschitzModification SubgraphBoxProduct SubgraphBoxAction
  SubgraphBoxTop SubgraphPushforwardImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphChartLebesgueAction.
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
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hFullX :=
  (fun (y : X) (_ : True) => norm_full_domain_interior NX y).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation chi r := (@CharacteristicFunction.value R Z (Qo r)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation gt r :=
  (subgraph_graph_map (subgraph_lipschitz_modification f r)).
Local Notation Push r hr := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n setT setT hFullZ hU (gt r) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hLip hr) (A r hr)
  (@subgraph_open_cube_flat R h2 n r hr)).
Local Notation D h := (@current_test_space R h2 (n + 1) setT h n).
Local Notation test h := (@current_test_value R h2 (n + 1) setT h n).
Local Notation eval h := (@current_value R h2 (n + 1) setT h n).

(** Source for [subgraph_chart_lebesgue_action]: the first display
    of 4.1.25, p. 383, applied to the localized graph pushforward in
    Federer 4.5.9 (1), p. 486. This yields the common integral behind
    the contractions on p. 487 (supplied proof detail). *)
Lemma subgraph_chart_lebesgue_action r (hr : 0 < r) (psi : D hU) :
  is_measure_integral Leb
    (@current_lipschitz_lebesgue_action_integrand R n (n + 1) n
      (gt r) (fun x => chi r x *: top) (test hU psi))
    (eval hU (Push r hr) psi)%:E.
Proof.
have [L [hL hf]] := subgraph_lipschitz_modification_lipschitz hLip hr.
have hG : @is_metric_lipschitz R EZ EX setT (gt r).
  exact: subgraph_graph_metric_lipschitz hL hf.
have [xi [hValues [eA _]]] := @current_bounded_characteristic_current_exists
  R h2 n (Qo r) (@subgraph_open_cube_measurable R n r hr)
  (@subgraph_open_cube_bounded R n r hr).
have eRaw : @compact_summable_multivector_ambient_value R h2 n n
    setT hFullZ xi = (fun x => chi r x *: top).
  apply: funext => x.
  pose y : current_domain R n setT := exist _ x (mem_set Logic.I).
  change (@compact_summable_multivector_ambient_value R h2 n n
    setT hFullZ xi (set_val y) = chi r (set_val y) *: top).
  by rewrite compact_summable_multivector_ambient_inside hValues.
have hIntegral := @current_lipschitz_lebesgue_action R h2 n (n + 1) n
  xi (gt r) hG.
rewrite eRaw in hIntegral.
move: psi; rewrite (Prop_irrelevance hU hFullX) => psi.
move: (subgraph_modification_graph_local hLip hr)
  (@subgraph_open_cube_flat R h2 n r hr).
have eChar : A r hr = @euclidean_characteristic_current R h2 n (Qo r)
    (@subgraph_open_cube_measurable R n r hr).
  exact: current_open_restriction_identity.
rewrite eChar -eA => hLoc hFlat.
rewrite (Prop_irrelevance hLoc (metric_lipschitz_is_local hG)).
rewrite (Prop_irrelevance hFlat
  (@current_lipschitz_lebesgue_action_density_flat R h2 n n setT hFullZ xi)).
exact: hIntegral.
Qed.

End SubgraphChartLebesgueAction.
