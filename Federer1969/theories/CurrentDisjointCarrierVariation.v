(** Federer (1969), 4.2.29, p. 435. The actual variations
    of block currents on pairwise disjoint measurable
    carriers add on every subset. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  CurrentRepresentableLinear
  CurrentSupportExtensionality CurrentRadonSupport CurrentVariationSubadditive
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentScaledVariationAndOrientation NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureFiniteAdditivity
  MeasureAlmostBasic MeasureFiniteClosure MeasureNullModification
  MeasureScaleIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentDisjointCarrierVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW p).
Local Notation WT := (current_domain R n W).
Local Notation Rep := (@is_integration_representable_current R h2 n p W hW).
Local Notation spt := (@current_support R h2 n W hW p).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n p W hW T hT).
Local Notation var T hT := (@CurrentOpenAmbientVariation.value R h2 n p W hW
  T hT).
Local Notation hm T hT := (@current_open_ambient_variation_measure R h2 n p W
  hW T hT).
Local Notation actual T hT := (@current_open_ambient_variation_actual R h2 n
  p W hW T hT).

(** Source for [ambient_variation_proof_irrelevance]: the original variation
  with arbitrary representation witnesses, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma ambient_variation_proof_irrelevance (T : C) (hT hT' : Rep T) :
  var T hT = var T hT'.
Proof. by have -> : hT = hT' := Prop_irrelevance _ _. Qed.

(** Source for [ambient_variation_zero]: the original variation of the zero
  summand, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma ambient_variation_zero (h0 : Rep (0 : C)) A :
  var 0 h0 A = 0%E.
Proof.
have hSupp : spt 0 = set0.
  apply/seteqP; split; last by move=> x [].
  exact: (@current_empty_support_iff_zero R h2 n p W hW (0:C)).2 (erefl _).
have hNull := @current_radon_outside_support_null R h2 n p W hW 0 h0.
have e : [set x : WT | ~ spt 0 (set_val x)] = setT.
  rewrite hSupp; apply/seteqP; by split=> x _.
rewrite e in hNull.
have hmu := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2
  n p W hW 0 h0)).
rewrite (actual 0 h0) /measure_pushforward.
exact: (@measure_null_subset R WT _ hmu _ setT (@subsetT WT _) hNull).
Qed.

(** Source for [ambient_variation_subadd]: subadditivity of the original
  ambient variation, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma ambient_variation_subadd (T S : C) (hT : Rep T) (hS : Rep S)
    (hTS : Rep (T+S)) A :
  (var (T+S) hTS A <= var T hT A + var S hS A)%E.
Proof.
rewrite (actual (T+S) hTS) (actual T hT) (actual S hS) /measure_pushforward.
exact: (@current_variation_subadditive R h2 n p W hW T S hT hS hTS _).
Qed.

Variable I : finType.
Variable P : I -> C.
Variable hP : forall i, Rep (P i).
Local Notation sum_i l := (\sum_(i <- l) P i).

(** Source for [represented_sequence_sum]: representability of the actual
  finite sum, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma represented_sequence_sum l : Rep (sum_i l).
Proof.
elim: l=> [|i l IH]; first by rewrite big_nil; exact: represented_current_zero.
rewrite big_cons.
have h := @represented_current_linear R h2 n p W hW 1 (P i) (sum_i l) (hP i) IH.
by rewrite scale1r in h.
Qed.

(** Source for [current_ambient_variation_sequence_subadditive]:
    the ambient variation of a finite sum is bounded by the
    sum of the variations, by 4.1.5, p. 349, as used for
    the local block identities in Federer 4.2.29, p. 435. *)
Lemma current_ambient_variation_sequence_subadditive l (hSum : Rep (sum_i l))
  A :
  (var (sum_i l) hSum A <= \sum_(i <- l) var (P i) (hP i) A)%E.
Proof.
elim: l hSum=> [|i l IH].
- rewrite !big_nil=> h0; by rewrite ambient_variation_zero.
rewrite !big_cons=> hSum.
have hTail := represented_sequence_sum l.
apply: le_trans (ambient_variation_subadd (hP i) hTail hSum A) _.
exact: leeD (lexx _) (IH hTail).
Qed.

Variable B : I -> set X.
Hypothesis hDisj : forall i j x, B i x -> B j x -> i = j.
Hypothesis hCarried : forall i, var (P i) (hP i) (~` B i) = 0%E.
Variable hSum : Rep (\sum_i P i).
Local Notation S := (\sum_i P i).
Hypothesis hMeas : forall i, measure_measurable (var S hSum) (B i).

(** Source for [current_disjoint_carrier_variation]: exact
    additivity of the variations of the disjoint blocks in
    Federer 4.2.29, p. 435. The reverse bound uses the
    complementary current sum on each original carrier. *)
Theorem current_disjoint_carrier_variation A :
  var S hSum A = \sum_i var (P i) (hP i) A.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- exact: current_ambient_variation_sequence_subadditive hSum A.
have hCell i : var (P i) (hP i) A = var (P i) (hP i) (B i `&` A).
  apply: (@measure_null_modification_value R XT _ (hm (P i) (hP i))
    _ _ (~` B i) (hCarried i)).
  move=> x hx.
  have hxB : B i x by apply: contrapT.
  split; first by move=> hxA; exact: conj hxB hxA.
  by move=> [_ hxA].
have hBound i : (var (P i) (hP i) (B i `&` A) <= var S hSum (B i `&` A))%E.
  pose l := seq.filter (fun j => j != i) (index_enum I).
  pose T := sum_i l.
  have e : S = P i + T by rewrite (bigD1 i) //= /T /l big_filter.
  have hTail : Rep T := represented_sequence_sum l.
  have hNeg : Rep (-T).
    have h := @represented_current_difference R h2 n p W hW 0 T
      (@represented_current_zero R h2 n p W hW) hTail.
    by rewrite sub0r in h.
  have hT0 : var T hTail (B i `&` A) = 0%E.
    apply/eqP; rewrite eq_le (measure_nonnegative (hm T hTail)) andbT.
    apply: le_trans (current_ambient_variation_sequence_subadditive hTail (B
  i `&` A)) _.
    rewrite big_seq big1 // => j hj.
    have hji : j != i by move: hj; rewrite /l mem_filter; case/andP.
    apply: (@measure_null_subset R XT _ (hm (P j) (hP j)) _ (~` B j) _
  (hCarried j)).
    move=> x [hxI _] hxJ.
    have eJ : j = i := esym (@hDisj i j x hxI hxJ).
    by move: hji; rewrite eJ eqxx.
  have hNeg0 : var (-T) hNeg (B i `&` A) = 0%E.
    have hNeg' : Rep ((-1 : R)*:T) by rewrite scaleN1r.
    have eNeg := @current_scaled_variation R h2 n p W hW T hTail (-1) hNeg'.
    have eNorm : mu (-T) hNeg = mu T hTail.
      move: hNeg' eNeg; rewrite scaleN1r=> hh hE.
      have eRep : hh = hNeg := Prop_irrelevance _ _.
      rewrite eRep /measure_scale normrN1 in hE.
      rewrite hE.
      by apply: funext=> E; rewrite mul1e.
    by rewrite (actual (-T) hNeg) eNorm -(actual T hTail).
  have eP : S + (-T) = P i by rewrite e -addrA addrN addr0.
  have hP' : Rep (S + (-T)) by rewrite eP.
  have hSub := ambient_variation_subadd hSum hNeg hP' (B i `&` A).
  move: hSub; rewrite hNeg0 adde0.
  move: hP'; rewrite eP=> hP'.
  by rewrite (ambient_variation_proof_irrelevance hP' (hP i)).
have hBoth : (\sum_i var (P i) (hP i) A <= \sum_i var S hSum (B i `&` A))%E.
  apply: lee_sum=> i _; by rewrite hCell.
apply: le_trans hBoth _.
pose F := [fset i in enum I]%fset.
have h := @measure_finite_disjoint_additivity R XT I
  (measure_restrict (var S hSum) A) (measure_restrict_is_measure (hm S hSum) A)
  B F (fun i _ => measure_restrict_measurable A (hMeas i)).
have hd i j : i \in F -> j \in F -> i != j -> forall x, B i x -> B j x -> False.
  move=> _ _ hneq x hi hj.
  have e := @hDisj i j x hi hj.
  by move: hneq; rewrite e eqxx.
have hEq := h hd.
have hSeq : perm_eq (F : seq I) (enum I).
  apply: uniq_perm; [exact: fset_uniq | exact: enum_uniq |].
  by move=> i; rewrite /F in_fset.
have eBig : (\sum_(i <- F) measure_restrict (var S hSum) A (B i)) =
    \sum_i var S hSum (B i `&` A).
  transitivity (\sum_(i <- enum I) measure_restrict (var S hSum) A (B i)).
  - exact: perm_big hSeq.
  rewrite -[RHS]big_enum.
  by apply: eq_bigr=> i _; rewrite /measure_restrict setIC.
rewrite eBig /measure_restrict in hEq; rewrite -hEq.
apply: (@measure_mono R XT _ (hm S hSum))=> x [hx _].
exact hx.
Qed.
End CurrentDisjointCarrierVariation.
