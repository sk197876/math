(** Whitney (1934), §12, (12.5)–(12.6), pp. 72–73.
    Apply the Leibniz formula to a partition term of the difference
    between the variable-order and fixed-order extensions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearSealed
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor SymmetricForms SymmetricOperatorNorm NormClassHigherUP
  NormHigherDifferentialUP NormClassHigherFields NormHigherDifferentialLocal
  ScalarVectorLeibnizBound EuclideanPartitionFamilyUP WhitneyDerivativeSums WhitneyFormBridge.
From Whitney1934 Require Import InfiniteExtensionTaylorTail InfiniteExtensionTailEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Definition whitney_12_partition_constant (R : realType) (V : nat -> R) i : R :=
  \sum_(j<i.+1) ('C(i,j))%:R*(V (i-j)%N * 60^+(i-j)).

Definition whitney_12_coefficient_constant (R : realType) q (C : R) : R :=
  q.+1%:R * C * 45^+q.+1.

Lemma whitney_12_leibniz_sum (R : realType) (V : nat -> R) p q i (d t h C : R) :
  (i <= p <= q)%N -> 0 < t -> t <= 60*h -> t <= 3*d -> 0 <= C ->
  (forall j, 0 <= V j) ->
  \sum_(j<i.+1) ('C(i,j))%:R*(V (i-j)%N/h^+(i-j)*
    (q.+1%:R*C*(15*t)^+(p.+1-j))) <=
  whitney_12_partition_constant V i * (whitney_12_coefficient_constant q C*t) * d^+(p-i).
Proof.
move=> /andP[ip pq] t0 th td C0 V0.
have d0 : 0 <= d by lra.
have K0 : 0 <= q.+1%:R*C by exact: mulr_ge0 (ler0n R _) C0.
rewrite /whitney_12_partition_constant !big_distrl; apply: ler_sum=> j _.
have ji : (j <= i)%N := leq_ord j.
apply: le_trans (@ler_wpM2l R _ (ler0n R _) _ _
  (@whitney_12_tail_leibniz_weight R p i j d t h (V (i-j)%N) (q.+1%:R*C)
    (andb_true_intro (conj ji ip)) t0 th td (V0 _) K0)) _.
have power15 : (15:R)^+(p.+1-j) <= 15^+q.+1.
  apply: ler_weXn2l; first by rewrite ler1n.
  have pq' : (p.+1 <= q.+1)%N := pq.
  exact: leq_trans (leq_subr j p.+1) pq'.
have power3 : (3:R)^+(p-i) <= 3^+q.+1.
  apply: ler_weXn2l; first by rewrite ler1n.
  exact: leq_trans (leq_subr i p) (leq_trans pq (leqnSn q)).
have power : (15:R)^+(p.+1-j)*3^+(p-i) <= 45^+q.+1.
  have -> : (45:R) = 15*3 by ring.
  rewrite exprMn; apply: ler_pM (exprn_ge0 _ (ler0n R _)) (exprn_ge0 _ (ler0n R _)) power15 power3.
pose factor := ('C(i,j))%:R * (V (i-j)%N*60^+(i-j)) * (q.+1%:R*C*t) * d^+(p-i).
have factor0 : 0 <= factor.
  apply: mulr_ge0; last exact: exprn_ge0 _ d0.
  apply: mulr_ge0; last exact: mulr_ge0 K0 (ltW t0).
  exact: mulr_ge0 (ler0n R _) (mulr_ge0 (V0 _) (exprn_ge0 _ (ler0n R _))).
have -> : ('C(i,j))%:R*(V (i-j)%N*60^+(i-j)*15^+(p.+1-j)*3^+(p-i)*
    (q.+1%:R*C*t)*d^+(p-i)) = factor*(15^+(p.+1-j)*3^+(p-i)) by rewrite /factor; ring.
change (is_true (factor*(15^+(p.+1-j)*3^+(p-i)) <=
  ('C(i,j))%:R*(V (i-j)%N*60^+(i-j))*(whitney_12_coefficient_constant q C*t)*d^+(p-i))).
have -> : ('C(i,j))%:R*(V (i-j)%N*60^+(i-j))*(whitney_12_coefficient_constant q C*t)*d^+(p-i) =
    factor*45^+q.+1 by rewrite /factor /whitney_12_coefficient_constant; ring.
exact (@ler_wpM2l R factor factor0 _ _ power).
Qed.

Section InfiniteExtensionSummand.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y N NY hN hNY).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y N NY hN hNY).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y N NY hN hNY).
Local Notation hZ i := (ContinuousMultilinear.laws i hN hNY).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation ew i := (@ContinuousMultilinear.evaluation R i E R^o N abs hN hAbs).
Local Notation WN i := (@ContinuousMultilinear.norm R i E R^o N abs hN hAbs).
Local Notation hW i := (ContinuousMultilinear.laws i hN hAbs).
Local Notation coefficient := (polynomial_taylor_coefficient (K:=R)).
Local Notation opnorm := (symmetric_operator_norm hN.1 NY).

Theorem whitney_12_summand_tail_bound (v : E -> R) (P Q : PolynomialFunction E Y)
    (a x : E) (p q i : nat) (d t h C : R) (V : nat -> R) (z : Z i) :
  (i <= p <= q)%N -> 0 < t -> t <= 60*h -> t <= 3*d -> N (x-a) <= 1 -> N (x-a) <= 15*t ->
  0 <= C -> (forall j, 0 <= V j) -> (polynomial_degree P <= q)%N -> (polynomial_degree Q <= q)%N ->
  (forall j, (j <= p)%N -> coefficient P j a = coefficient Q j a) ->
  (forall j, (p < j <= q)%N -> (opnorm (coefficient P j a-coefficient Q j a)%R <= C%:E)%E) ->
  norm_class_higher N abs (fun j => ew j) (fun j => WN j) setT v i ->
  (forall j w, (j <= i)%N -> has_norm_higher_differential N (fun l => ew l) (fun l => WN l) setT v j x w ->
    WN j w <= V j/h^+j) ->
  has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) setT (fun y => v y *: (P y-Q y)) i x z ->
  ZN i z <= whitney_12_partition_constant V i * (whitney_12_coefficient_constant q C*t) * d^+(p-i).
Proof.
move=> orders t0 th td near close C0 V0 deg_P deg_Q equal bound smooth_v derivative_v actual.
have [ip pq] := andP orders.
have [DP [eval_DP diff_DP]] := whitney_polynomial_fields_exist hNY (fun j => hZ j).
have [Dv [diff_Dv _]] := norm_class_higher_fields hN hAbs (fun j => hW j) smooth_v.
have polynomial_bound j (ji : (j <= i)%N) : ZN j (DP P j x-DP Q j x) <= q.+1%:R*C*(15*t)^+(p.+1-j).
  apply: (whitney_coefficient_difference_bound hNY (fun l => hZ l) eval_DP).
  have at_x : a+(x-a)=x by rewrite addrC subrK.
  have tail := @whitney_12_polynomial_tail_bound R m Y NY hNY P Q a (x-a) p q j C deg_P deg_Q
    (andb_true_intro (conj (leq_trans ji ip) pq)) C0 near equal bound.
  rewrite at_x in tail; apply: le_trans tail _.
  rewrite lee_fin; apply: (@ler_wpM2l R _ (mulr_ge0 (ler0n R _) C0)).
  have near0 := real_seminorm_nonnegative hN.1 (x-a).
  by apply: lerXn2r; rewrite ?nnegrE //; exact: le_trans near0 close.
have sum_bound := @whitney_12_leibniz_sum R V p q i d t h C orders t0 th td C0 V0.
apply: le_trans _ sum_bound.
apply: (norm_scalar_vector_higher_differential_bound hN hNY (fun j => hZ j) (fun j => hW j)
  (A:=setT) (phi:=v) (f:=fun y => P y-Q y) (k:=i) (a:=x)
  (Dphi:=fun j => Dv j x) (Df:=fun j => DP P j x-DP Q j x)
  (F:=fun j => V j/h^+j) (G:=fun j => q.+1%:R*C*(15*t)^+(p.+1-j)) I smooth_v).
- exact: (whitney_polynomial_difference_class hNY (fun j => hZ j) P Q (@whitney_whole_space_interior R m) i).
- by move=> j ji; exact: diff_Dv j ji x I.
- by move=> j _; exact: (whitney_polynomial_difference_field hNY (fun l => hZ l) diff_DP P Q j x).
- by move=> j ji; exact: derivative_v j _ ji (diff_Dv j ji x I).
- exact: polynomial_bound.
- exact: leqnn i.
- exact: actual.
Qed.

End InfiniteExtensionSummand.
