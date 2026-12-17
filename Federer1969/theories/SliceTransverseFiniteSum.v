(** Federer (1969), 4.3.11, p. 449: finite chart pieces of a
    partition of unity recombine at a fixed level. Apply the
    current linearity of 4.3.1, pp. 435–437, to the finite sum
    obtained from 3.1.13, pp. 224–226. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry SmoothCompactSet
  FlatCurrentsUP FlatCurrentUnion LipschitzUP MapSliceBallForm MapSliceDefinition
  MapSliceImage MapSliceSupport MapSliceMassBound SlicePropertiesFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteSum.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation Flat a := (@is_flat_current R h2 N a U hU).
Local Notation ev := (@current_value R h2 N U hU k).
Variable f : X->Y.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable z : Y.
Local Notation At T hT S := (@is_map_slice_at R h2 N n k U hU f hf T hT z S).
Local Notation Ball r := (@map_slice_ball_form R h2 n z r).
Local Notation h0 := (@flat_current_zero R h2 N m U hU).

(** Source for [scalar_slice_zero]: supporting step for the partition sum for
    the prescribed-level slice in Federer 4.3.11, p. 449, and the slice
    definition in 4.3.1, p. 437. *)
Local Lemma scalar_slice_zero : At 0 h0 0.
Proof.
move=> psi.
have hZ r : @map_slice_functional R h2 N n k U hU f hf 0 h0 (Ball r) psi=0.
  apply: (@map_slice_functional_disjoint_zero R h2 N n k U hU f hf 0 h0
    (Ball r) psi (map_slice_ball_form_baire h2 z r)).
  move=> x hx; exfalso.
  exact: (@current_support_zero_subset R h2 N m U hU
    (@smooth_compact_empty R X (NX N) (hNX N) U) x hx).
move=> e he; exists 1; split; first exact: ltr01.
move=> r hr hR.
by rewrite map_slice_ball_quotient_value hZ mulr0 linear0 hom_zeroE subrr normr0.
Qed.

(** Source for [slice_transverse_finite_sum]: recombination of
    compact chart pieces at the specified value in Federer
    4.3.11, p. 449. Each piece can have its own compact index. *)
Theorem slice_transverse_finite_sum (I : finType) (T : I->C m) (S : I->C k)
    (hT : forall i, Flat m (T i)) :
  (forall i, At (T i) (hT i) (S i)) ->
  exists hSum : Flat m (\sum_i T i), At (\sum_i T i) hSum (\sum_i S i).
Proof.
move=> hAt.
have hSeq (l : seq I) : exists hL : Flat m (\sum_(i<-l) T i),
    At (\sum_(i<-l) T i) hL (\sum_(i<-l) S i).
  elim: l=> [|i l [hL hSL]].
  - rewrite !big_nil; by exists h0; exact: scalar_slice_zero.
  rewrite !big_cons.
  pose V := \sum_(j<-l) T j.
  pose W := \sum_(j<-l) S j.
  have hP : Flat m (T i+V).
    rewrite -[T i]scale1r.
    exact: (@flat_current_linear_combination R h2 N m U hU 1 (T i) V (hT i) hL).
  exists hP.
  have h := @slice_at_linear R h2 N n U hU f hf k 1 (T i) V (T i+V)
    (hT i) hL hP z (S i) W (esym (congr1 (fun t=>t+V) (scale1r (T i)))) (hAt i) hSL.
  by rewrite scale1r in h.
exact: (hSeq (index_enum I)).
Qed.
End FiniteSum.
