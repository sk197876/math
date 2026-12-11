(** Federer (1969), 4.5.9 (14), p. 493. For the compact local
    representatives of S, 4.1.28(4) provides the actual simple tangent
    field to which the slicing theorem 4.3.8 applies. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorNorm AssociatedSubspace
  SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  IntegralCurrentClassesUP RectifiableCurrentBasic
  CurrentLipschitzCompactImage RectifiableIntegerTangentEquivalence
  IntegerTangentDensityMassData CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentCarriedAmbientDensityVariation
  HausdorffMeasure MeasureRectifiableSubset MeasureApproximateTangentUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureNullModification PartialFunctionBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionRectifiableField.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation H := (@hausdorff_measure R XI m).
Local Notation VN := (@current_vector_mass R h2 N m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 N m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 N U hU m).

(** Source for [subgraph_core_section_rectifiable_field]: the
    use of 4.1.28(4), p. 385, to supply compact fields in the proof
    of Federer 4.5.9 (14), p. 493. The literal nonzero set differs
    from the field's tangent carrier only on a Hausdorff-null set. *)
Lemma subgraph_core_section_rectifiable_field (T : C) :
  (0 < m)%N -> @is_rectifiable_current R h2 N U hU m T ->
  exists K : smooth_compact_set hNX U, exists xi : X -> exterior_power X m,
    @is_current_rectifiable_field R h2 N m U K xi /\
    @is_current_rectifiable_source R h2 N m U hU xi T /\
    @compact XT (@current_support R h2 N U hU m T) /\
    measure_almost_everywhere_on H (current_rectifiable_field_locus xi)
      [set x | exists q : nat, (0 < q)%N /\ VN (xi x) = q%:R].
Proof.
move=> hm hT.
have [K hK] := hT.
have hComp := @flat_supported_current_compact R h2 N m U hU K T
  (@rectifiable_current_flat_supported R h2 N m U hU K T hK).
have hInt := (@rectifiable_integer_tangent_equivalence R h2 N m U hU
  T hm hComp).1 hT.
have [B [g [hB [hRect [hSpt [hOff [hLp [_ [_ [hAct hGeom]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 N m U hU T hInt.
pose W := current_rectifiable_field_locus g.
have hWB : W `<=` B.
  move=> x hx; apply: contrapT => hnB.
  by move: hx; rewrite /W /current_rectifiable_field_locus /= (hOff x hnB) eqxx.
have hH := @hausdorff_measure_is_measure R XI m.
have hSome := (measure_almost_everywhere_on_implication _ _ _).1 hGeom.
pose G := [set x | exists q : nat, simple (g x) /\ (0 < q)%N /\
  @exterior_norm R h2 X (@euclidean_inner_product R N)
    (@euclidean_inner_productP R N) m (g x) = q%:R /\
  measure_approximate_tangent_cone hNX (measure_restrict H B) m x =
    [set v | FedererSimple.T (g x) v]].
have hNatural x : G x -> exists q : nat, (0 < q)%N /\ VN (g x) = q%:R.
  move=> [q [hS [hQ [hLen _]]]].
  exists q; split; first exact: hQ.
  by rewrite (@current_simple_vector_euclidean_norm R h2 N m (g x)
    (fun _ => hS)) hLen.
have hNonzero x : G x -> W x.
  move=> hx; have [q [hQ hNorm]] := hNatural x hx.
  apply/eqP => e.
  move: hQ; rewrite -(@ltr0n R) -hNorm e.
  by rewrite (real_seminorm_zero hVN.1) ltxx.
have hDiff : H (B `\` W) = 0%E.
  apply: (measure_null_subset hH _ hGeom) => x [hx hn].
  split; first exact: hx.
  by move=> h; exact: hn (hNonzero x h).
have eH : measure_restrict H B = measure_restrict H W.
  apply: funext => D.
  apply: (@measure_null_modification_value R XI H hH _ _ (B `\` W) hDiff).
  move=> x hn; split=> [[hx hD] | [hx hD]]; split=> //.
  - by apply: contrapT => hnW; exact: hn (conj hx hnW).
  exact: hWB x hx.
exists K, g; split; last first.
  split; first exact: hAct.
  split; first exact: hComp.
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono hH _ hSome) => x hx hWx.
  exact: hNatural x (hx (hWB x hWx)).
constructor.
- exact: hLp.2.1.1.
- exact: (@current_total_lone_mass_summable R h2 N m H hH g hLp).
- move=> x hx; apply: hOff => hBx; apply: hx.
  exact: (@rectifiable_current_support R h2 N m U hU K T hK x (hSpt x hBx)).
- exact: (@measure_rectifiable_subset R XI H m B W hWB hRect).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hH _ hSome) => x hx hWx.
have [q [hSimple [_ [_ hTan]]]] := hx (hWB x hWx).
split; first exact: hSimple.
by rewrite -eH.
Qed.

End SubgraphCoreSectionRectifiableField.
