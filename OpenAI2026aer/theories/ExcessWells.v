(** OpenAI (2026), Section 5.3.
    A smooth height multiplier for a finite set of wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From OpenAI2026aer Require Import HeightCalculus ExcessMix
  ExcessMixVector ExcessMixLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessWells.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Variable s : R.
Local Notation sq b z := (N (z-b)^+2).

(** Source for [aer_excess_moment]: blueprint ex:new-multipliers
    and eq:ex:moment. Away from the wells the reciprocal
    is the sum of the reciprocal squared distances
    and the reciprocal squared radius. *)
Fixpoint aer_excess_moment (W : seq E) (z : E) : R :=
  if W is b :: U then mix (aer_excess_moment U z) (sq b z) else s^+2.

Local Notation M := aer_excess_moment.

(** Source for [aer_excess_vector]: blueprint eq:ex:multiplier-bounds.
    Use the same half-gradient in both tests. *)
Fixpoint aer_excess_vector (W : seq E) (z : E) : E :=
  if W is b :: U then
    @aer_excess_mix_vector R n (M U z) (sq b z) (aer_excess_vector U z) (z-b)
  else 0.

Local Notation V := aer_excess_vector.

(** Source for [aer_excess_linear]: blueprint eq:ex:multiplier-bounds. *)
Fixpoint aer_excess_linear (W : seq E) (z w : E) : E :=
  if W is b :: U then
    @aer_excess_mix_linear R n (M U z) (sq b z) (V U z) (z-b)
      (aer_excess_linear U z) w
  else 0.

Local Notation D := aer_excess_linear.
Hypothesis sp : 0 < s.

(** Source for [aer_excess_moment_nonnegative]: blueprint eq:ex:moment. *)
Lemma aer_excess_moment_nonnegative (W : seq E) z : 0 <= M W z.
Proof.
elim: W=> [|b U ih]; first exact (sqr_ge0 s).
exact (mulr_ge0 (divr_ge0 (sqr_ge0 _) (addr_ge0 ih (sqr_ge0 _))) ih).
Qed.

(** Source for [aer_excess_moment_positive]: blueprint eq:ex:moment. *)
Lemma aer_excess_moment_positive (W : seq E) z :
    z \notin W -> 0 < M W z.
Proof.
elim: W=> [|b U ih] /=; first by move=> _; exact (exprn_gt0 2 sp).
rewrite in_cons negb_or=> /andP[ne far].
have ap := ih far.
have bp : 0 < sq b z by rewrite exprn_gt0 // inner_norm_gt0 subr_eq0.
exact (mulr_gt0 (divr_gt0 bp (addr_gt0 ap bp)) ap).
Qed.

(** Source for [aer_excess_well_denominator]: blueprint ex:new-multipliers.
    At a newly added well the old height is positive. *)
Lemma aer_excess_well_denominator b (U : seq E) z :
    uniq (b :: U) -> 0 < M U z+sq b z.
Proof.
move=> /andP[out _].
case: (eqVneq z b)=> [->|ne].
- apply: (lt_le_trans (@aer_excess_moment_positive U b out)); by rewrite lerDl sqr_ge0.
have bp : 0 < sq b z by rewrite exprn_gt0 // inner_norm_gt0 subr_eq0.
apply: (lt_le_trans bp); by rewrite lerDr aer_excess_moment_nonnegative.
Qed.

(** Source for [aer_excess_well_upper]: blueprint eq:ex:moment.
    The scalar is bounded by the square of the radius
    and the squared distance to each well. *)
Theorem aer_excess_well_upper (W : seq E) z :
    uniq W -> M W z <= s^+2 /\ forall b, b \in W -> M W z <= sq b z.
Proof.
elim: W=> [|b U ih] uq; first by split.
have pos := aer_excess_well_denominator z uq.
have [_ left right] := @aer_excess_mix_size R (M U z) (sq b z)
  (aer_excess_moment_nonnegative U z) (sqr_ge0 _) pos.
have [first next] := ih (andP uq).2.
split; first exact (le_trans left first).
move=> p; rewrite in_cons=> /orP[/eqP->|inside]; first exact right.
exact (le_trans left (next _ inside)).
Qed.

(** Source for [aer_excess_well_lower]: blueprint eq:ex:moment.
    The comparison with the clipped squared distance
    loses at most one plus the number of wells. *)
Theorem aer_excess_well_lower (W : seq E) z r :
    uniq W -> r <= s^+2 -> (forall b, b \in W -> r <= sq b z) ->
    r <= (size W).+1%:R*M W z.
Proof.
move=> uq sr.
elim: W uq=> [|b U ih] uq all; first by rewrite /= mul1r.
have pos := aer_excess_well_denominator z uq.
have one := all b (mem_head b U).
have rest := ih (andP uq).2 (fun p h => all p (ltac:(by rewrite in_cons h orbT))).
rewrite /= -[(size U).+2%:R]natr1.
exact (@aer_excess_mix_lower R (M U z) (sq b z) (aer_excess_moment_nonnegative U z)
  (sqr_ge0 _) pos _ r rest one).
Qed.

(** Source for [aer_excess_vector_bound]: blueprint eq:ex:multiplier-bounds. *)
Theorem aer_excess_vector_bound (W : seq E) z :
    uniq W -> N (V W z)^+2 <= M W z.
Proof.
elim: W=> [|b U ih] uq; first by rewrite /= inner_norm0 expr0n sqr_ge0.
exact (@aer_excess_mix_vector_square R n (M U z) (sq b z) (V U z) (z-b)
  (aer_excess_moment_nonnegative U z) (sqr_ge0 _) (aer_excess_well_denominator z uq)
  (ih (andP uq).2) (lexx _)).
Qed.

(** Source for [aer_excess_linear_bound]: blueprint eq:ex:multiplier-bounds.
    The bound is uniform even as wells approach each other. *)
Theorem aer_excess_linear_bound (W : seq E) z w :
    uniq W -> N (D W z w-w) <= 5*N w.
Proof.
elim: W=> [|b U ih] uq.
- by rewrite /= sub0r inner_normN; apply: (ler_peMl (inner_norm_nonnegative hB w));
    rewrite ler1n.
have [le _ _] := @aer_excess_mix_linear_bounds R n (M U z) (sq b z) (V U z)
  (z-b) (D U z) (aer_excess_moment_nonnegative U z) (sqr_ge0 _)
  (aer_excess_well_denominator z uq) (aer_excess_vector_bound z (andP uq).2)
  (lexx _) w (ih (andP uq).2).
exact le.
Qed.
End ExcessWells.
