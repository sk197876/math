(** Federer (1969), 4.2.29, p. 435. The local positive
    blocks have positive integer coefficients for a positive
    chain, after removing zero terms. Conversely a sum with
    nonnegative coefficients is positive on the common patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  ComplexEuclideanCoordinates ExteriorGrading ExteriorMaps ComplexOrientation
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentOpenRestriction
  CurrentLocalOpenTraceRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentScaledVariationAndOrientation
  CurrentMassZeroDetection CurrentBlockLocalRestriction
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP HolomorphicChainUP
  HolomorphicOpenPositiveTrace
  HolomorphicNegativeBlockCoefficient HausdorffMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureScaleIntegral
  MeasureRestriction MeasurePushforward MeasureNullModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicBlockSign.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Local Notation HM := (@hausdorff_measure R XT p).
Variables W U : set CX.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation WT := (current_domain R (n+n) WR).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p WR
  hW).
Local Notation spt := (@current_support R h2 (n+n) WR hW p).
Local Notation mu Q hQ := (@NormalisedCurrent.measure R h2 (n+n) p WR hW Q hQ).
Local Notation eta Q hQ := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p
  WR hW Q hQ).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value R h2 (n+n) p
  WR hW Q hQ).
Local Notation HolPos Q := (@is_holomorphic_chain_positive R n h2 W hW U m Q).
Hypotheses (hU : @open XT UR) (hUW : UR `<=` WR).
Variables (I : finType) (P : I -> C) (hP : forall i, Rep (P i)).
Variables (B : I -> set X) (E : set X).
Hypothesis hNull : HM E = 0%E.
Hypothesis hBounds : forall i, HolPos (P i) /\ B i `<=` UR /\
  spt (P i) `<=` @closure XT (B i) /\ var (P i) (hP i) = measure_restrict HM
  (B i).
Hypothesis hSeparate : forall i j, i <> j -> B i `&` @closure XT (B j) `<=` E.

Local Notation O i := (@block_separation_open XT I B UR i).
(** Source for [piece_open]: openness of the patch isolating one block,
  supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma piece_open i : @open XT (O i).
Proof. exact: block_separation_open_is_open hU. Qed.
(** Source for [piece_inside]: inclusion of the isolating patch in the
  original open region, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma piece_inside i : O i `<=` UR.
Proof. by move=> x []. Qed.
(** Source for [piece_domain]: inclusion of the isolating patch in the
  ambient domain, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma piece_domain i : O i `<=` WR.
Proof. by move=> x hx; exact: (@hUW x (@piece_inside i x hx)). Qed.
Local Notation hO i := (@current_block_open_interior R (n+n) (O i)
  (@piece_open i)).
Local Notation restrict i := (@current_open_restriction R h2 (n+n) p (O i) WR
  (hO i) hW (@piece_domain i)).
(** Source for [piece_carries]: the carrier of the isolated block off the
  null frontier, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma piece_carries i : B i `\` E `<=` O i.
Proof.
apply: (@block_separation_open_carries XT I B UR E i).
- exact: (hBounds i).2.1.
by move=> j hij; exact: (@hSeparate i j hij).
Qed.

Variable T : C.
Variable hT : Rep T.
Variable c : I -> R.
Hypothesis hSum : spt (T - \sum_i c i *: P i) `<=` WR `\` UR.

(** Source for [single_block_action]: the action of the one remaining block
  on its patch, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma single_block_action i : restrict i T = c i *: restrict i (P i).
Proof.
apply: (@current_single_block_local_restriction R h2 (n+n) p WR (O i)
  hW (@piece_open i) (@piece_domain i) I T P c i).
- by move=> x [hxS hxO]; exact: (@hSum x hxS).2 (@piece_inside i x hxO).
move=> j hij x [hxS hxO].
have hxC := (hBounds j).2.2.1 x hxS.
exact: (@block_separation_open_excludes XT I B UR i j hij x (conj hxO hxC)).
Qed.

(** Source for [holomorphic_negative_block_current_zero]:
    the negative terms in the representation of a positive
    chain in Federer 4.2.29, p. 435 have zero actual mass. *)
Lemma holomorphic_negative_block_current_zero i :
  HolPos T -> c i < 0 -> P i = 0.
Proof.
move=> hPos hi.
have hZero := @holomorphic_negative_coefficient_null R h2 n m W U hW
  (O i) (hO i) (@piece_domain i) (@piece_inside i) T (P i) hT (hP i)
  (c i) hPos (hBounds i).1 hi (single_block_action i).
have hMass : var (P i) (hP i) setT = 0%E.
  rewrite (hBounds i).2.2.2 /measure_restrict setIT.
  have h := @measure_null_modification_value R XT HM
    (@hausdorff_measure_is_measure R XT p) (B i) (B i `&` O i) E hNull.
  rewrite h; first by move: hZero; rewrite (hBounds i).2.2.2 /measure_restrict.
  move=> x hxE; split; last by move=> [hx _].
  by move=> hx; split=> //; exact: (@piece_carries i x (conj hx hxE)).
apply: (@current_mass_zero_implies_zero R h2 (n+n) p WR hW (P i)).
by rewrite -(@current_open_ambient_variation_total R h2 (n+n) p WR hW (P i)
  (hP i)).
Qed.

(** Source for [piece_nonnegative_positive]: the normalized sign for a
  nonnegative block coefficient, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma piece_nonnegative_positive i : 0 <= c i ->
  measure_almost_everywhere_on (mu T hT) [set x : WT | O i (set_val x)]
    [set x : WT | Positive (eta T hT x)].
Proof.
move=> hi.
pose hR := @current_local_open_restriction_representable R h2 (n+n) p
  (O i) WR (hO i) hW (@piece_domain i) (P i) (hP i).
pose hS := @current_local_open_restriction_representable R h2 (n+n) p
  (O i) WR (hO i) hW (@piece_domain i) T hT.
apply: (@holomorphic_open_normalized_positive R h2 n m W hW T hT
  (O i) (hO i) (@piece_domain i) hS).2.
have hPos := (@holomorphic_chain_positive_representative R h2 n m W hW
  (P i) (hP i) U).1 (hBounds i).1.
have hPos' : measure_almost_everywhere_on (mu (P i) (hP i))
    [set x : WT | O i (set_val x)] [set x | Positive (eta (P i) (hP i) x)].
  have hm := distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 (n+n) p WR hW (P i) (hP i))).
  apply: (@measure_null_subset R WT _ hm _ _ _ hPos).
  by move=> x [hx hn]; split=> //; exact: (@piece_inside i (set_val x) hx).
have hP' := (@holomorphic_open_normalized_positive R h2 n m W hW (P i) (hP i)
  (O i) (hO i) (@piece_domain i) hR).1 hPos'.
move: hS; rewrite (single_block_action i)=> hS.
pose VT := current_domain R (n+n) (O i).
pose Q := restrict i (P i).
pose D := c i *: Q.
pose gamma := @NormalisedCurrent.measure R h2 (n+n) p (O i) (hO i) Q hR.
pose delta := @NormalisedCurrent.measure R h2 (n+n) p (O i) (hO i) D hS.
pose xi := @NormalisedCurrent.auxiliary_density R h2 (n+n) p (O i) (hO i) Q hR.
pose zeta := @NormalisedCurrent.auxiliary_density R h2 (n+n) p (O i) (hO i) D
  hS.
change (measure_almost_everywhere delta [set x : VT | Positive (zeta x)]).
have hScale := @current_scaled_variation R h2 (n+n) p (O i) (hO i) Q hR (c i)
  hS.
case: (ltP 0 (c i))=> [hPosC | hNot].
- have hPosD : measure_almost_everywhere delta [set x : VT | Positive (xi x)].
    rewrite /delta hScale; exact: measure_scale_almost_everywhere hP'.
  have hEq := @current_scaled_positive_orientation R h2 (n+n) p
    (O i) (hO i) Q hR (c i) hS hPosC.
  have hm := distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 (n+n) p (O i) (hO i) D hS)).
  apply: (@measure_almost_everywhere_mono R VT delta hm _ _ _
    (measure_almost_everywhere_and hm hPosD hEq)).
  move=> x [hx he]; change (zeta x = xi x) in he.
  by change (Positive (zeta x)); rewrite he.
have e : c i = 0 by apply/eqP; rewrite eq_le hNot hi.
by rewrite /measure_almost_everywhere /delta hScale /measure_scale e normr0
  mul0e.
Qed.

(** Source for [holomorphic_nonnegative_block_sum_positive]:
    a local sum of positive blocks with nonnegative
    coefficients is positive, as needed for the closure
    under addition in Federer 4.2.29, pp. 434–435. *)
Theorem holomorphic_nonnegative_block_sum_positive :
  (forall i, 0 <= c i) ->
  (forall A : set X, var T hT (UR `&` A) =
    \sum_i (`|c i|%:E * var (P i) (hP i) A)%E) -> HolPos T.
Proof.
move=> hNonneg hVar.
apply: (@holomorphic_chain_positive_representative R h2 n m W hW T hT U).2.
pose F := UR `\` (\bigcup_i O i).
have hNullF : var T hT F = 0%E.
  have e : UR `&` F = F by apply/seteqP; split=> x; [by case | by move=> hx;
  split=> //; exact hx.1].
  rewrite -{1}e hVar big1 // => i _.
  have hNF : var (P i) (hP i) F = 0%E.
    rewrite (hBounds i).2.2.2 /measure_restrict.
    apply: (@measure_null_subset R XT HM (@hausdorff_measure_is_measure R XT p)
      _ E _ hNull).
    move=> x [hxB hxF].
    apply: contrapT=> hE; apply: hxF.2.
    exists i; first exact Logic.I.
    exact: (@piece_carries i x (conj hxB hE)).
  by rewrite hNF mule0.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n+n) p WR hW T hT)).
pose F' : set WT := set_val @^-1` F.
pose Bad i : set WT := [set x | O i (set_val x)] `\` [set x | Positive (eta T
  hT x)].
have hN : mu T hT (\bigcup_i Bad i) = 0%E.
  apply: (@measure_null_countable_union R WT I _ hm setT Bad (countableP _)).
  by move=> i _; exact: piece_nonnegative_positive (hNonneg i).
have hF' : mu T hT F' = 0%E.
  by rewrite -[mu T hT F']/(measure_pushforward (@set_val XT WR) (mu T hT) F)
    -(@current_open_ambient_variation_actual R h2 (n+n) p WR hW T hT).
apply: (@measure_null_subset R WT _ hm _ (F' `|` (\bigcup_i Bad i)) _
  (@measure_null_union R WT _ hm _ _ hF' hN)).
move=> x [hx hn]; case: (pselect ((\bigcup_i O i) (set_val x)))=> hHave.
- right; have [i _ hi] := hHave; by exists i; last split.
by left; split.
Qed.
End HolomorphicBlockSign.
