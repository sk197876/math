(** Federer (1969), 4.2.29, pp. 434–435. When two positive
    chains use the same local family, their block coefficients
    may be made nonnegative and added on that family. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  ComplexEuclideanCoordinates TopologicalBorel HausdorffMeasure
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentOpenAmbientVariationSealed
  CurrentOpenBlockSumVariation MeasureRestriction MeasureBasic
  HolomorphicChainUP
  HolomorphicBlockSign.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicAdditionOnBlocks.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation p := (m+m)%N.
Local Notation HM := (@hausdorff_measure R XT p).
Variables W V : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation C := (@current_space R h2 (n+n) (pre W) hW p).
Local Notation spt := (@current_support R h2 (n+n) (pre W) hW p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p
  (pre W) hW).
Local Notation Pos Q := (@is_holomorphic_chain_positive R n h2 W hW V m Q).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value
  R h2 (n+n) p (pre W) hW Q hQ).
Hypotheses (hV : @open XT (pre V)) (hVW : pre V `<=` pre W).
Variables (I : finType) (Q : I -> C) (hQ : forall i, Rep (Q i)).
Variables (B : I -> set X) (E : set X).
Hypothesis hNull : HM E = 0%E.
Hypothesis hData : forall i, Pos (Q i) /\ B i `<=` pre V /\
  spt (Q i) `<=` @closure XT (B i) /\ var (Q i) (hQ i) = measure_restrict HM
  (B i).
Hypotheses (hBorel : forall i, @borel_set XT (B i))
  (hDisj : forall i j x, B i x -> B j x -> i = j)
  (hSep : forall i j, i <> j -> B i `&` @closure XT (B j) `<=` E).

(** Source for [nonnegative_block_coefficients]: elimination of vanishing
  terms with negative coefficients, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma nonnegative_block_coefficients (T : C) (hT : Rep T) (c : I -> R) :
  Pos T -> spt (T - \sum_i c i *: Q i) `<=` pre W `\` pre V ->
  exists d : I -> R, (forall i, 0 <= d i) /\
    spt (T - \sum_i d i *: Q i) `<=` pre W `\` pre V.
Proof.
move=> hPos hSupp.
pose d i := if c i < 0 then 0 else c i.
have hNonneg i : 0 <= d i.
  by rewrite /d; case hi : (c i < 0); rewrite // leNgt hi.
have eSum : (\sum_i d i *: Q i) = \sum_i c i *: Q i.
  apply: eq_bigr=> i _; rewrite /d.
  case hi : (c i < 0); last reflexivity.
  have e := @holomorphic_negative_block_current_zero R h2 n m W V hW
    hV hVW I Q hQ B E hNull hData hSep T hT c hSupp i hPos hi.
  by rewrite e !scaler0.
by exists d; split=> //; rewrite eSum.
Qed.

(** Source for [holomorphic_positive_addition_on_blocks]:
    two original positive chains admitting the same local
    blocks have positive sum in Federer 4.2.29, p. 434. *)
Theorem holomorphic_positive_addition_on_blocks (T S : C)
    (hT : Rep T) (hS : Rep S) (hTS : Rep (T+S)) (c d : I -> R) :
  Pos T -> Pos S ->
  spt (T - \sum_i c i *: Q i) `<=` pre W `\` pre V ->
  spt (S - \sum_i d i *: Q i) `<=` pre W `\` pre V -> Pos (T+S).
Proof.
move=> hPosT hPosS hSuppT hSuppS.
have [a [ha hA]] := @nonnegative_block_coefficients T hT c hPosT hSuppT.
have [b [hb hB]] := @nonnegative_block_coefficients S hS d hPosS hSuppS.
pose e i := a i + b i.
have he i : 0 <= e i by rewrite /e; exact: addr_ge0 (ha i) (hb i).
have hSum : spt (T+S - \sum_i e i *: Q i) `<=` pre W `\` pre V.
  pose P := \sum_i a i *: Q i.
  pose Z := \sum_i b i *: Q i.
  have e1 : (\sum_i e i *: Q i) = P+Z.
    by rewrite /P /Z -big_split /=; apply: eq_bigr=> i _; rewrite /e scalerDl.
  have e2 : T+S - (P+Z) = (T-P)+(S-Z).
    by rewrite opprD addrACA.
  rewrite e1 e2=> x hx.
  have h := @current_support_linear_union R h2 (n+n) p (pre W) hW
    1 (T-P) (S-Z) x.
  rewrite scale1r in h.
  by case: (h hx)=> hX; [exact: hA x hX | exact: hB x hX].
have hCarried i : @borel_set XT (B i) /\ B i `<=` pre V /\
    var (Q i) (hQ i) (~` B i) = 0%E.
  split; first exact: hBorel i.
  split; first exact: (hData i).2.1.
  by rewrite (hData i).2.2.2 /measure_restrict setICr
    (measure_empty (@hausdorff_measure_is_measure R XT p)).
have [_ hVar] := @current_open_block_sum_variation R h2 (n+n) p
  (pre W) (pre V) hW hV hVW I (T+S) hTS Q hQ e B hCarried hDisj hSum.
exact: (@holomorphic_nonnegative_block_sum_positive R h2 n m W V hW hV hVW
  I Q hQ B E hNull hData hSep (T+S) hTS e hSum he hVar).
Qed.
End HolomorphicAdditionOnBlocks.
