(** Federer (1969), 4.1.29, p. 387, separability assertion:
    the original pair source Omega_m(U) times Omega_(m+1)(U)
    has one countable dense family for its literal cost J.
    Reuse the two actual field families. No quotient of fields
    or norm on a different pair space is introduced. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets cardinality reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CompactSummableMultivectors CurrentLonePairImageUP CurrentLonePairCost
  CompactSummableMultivectorCountableDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_lone_pair_countable_density]:
    countable J approximation in the original pair source,
    supporting 4.1.29, p. 387. The two fields may have
    different compact supports; their original degrees, empty U
    and the zero-dimensional coefficient cases remain unchanged. *)
Theorem current_lone_pair_countable_density (R : realType)
    (h2 : (1+1:R)!=0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x) :
  exists D : set (@current_lone_pair_space R h2 n m U hU), countable D /\
    forall v : @current_lone_pair_space R h2 n m U hU,
    forall epsilon : R, 0<epsilon -> exists w, D w /\
      @current_lone_pair_cost R h2 n m U hU (v-w)<epsilon.
Proof.
have [A [hA hDenseA]] := @compact_summable_multivector_countable_density R h2 n m U hU.
have [B [hB hDenseB]] := @compact_summable_multivector_countable_density R h2 n m.+1 U hU.
exists (A `*` B); split; first exact: countableX hA hB.
move=> v epsilon hEpsilon.
have hHalf : 0<epsilon/2 by rewrite divr_gt0 // ltr0n.
have [a [ha hFirst]] := hDenseA v.1 (epsilon/2) hHalf.
have [b [hb hSecond]] := hDenseB v.2 (epsilon/2) hHalf.
exists (a,b); split; first by split.
change (@compact_summable_multivector_size R h2 n m U hU (v.1-a)+
  @compact_summable_multivector_size R h2 n m.+1 U hU (v.2-b)<epsilon).
have hSum := ltrD hFirst hSecond; by rewrite -splitr in hSum.
Qed.
