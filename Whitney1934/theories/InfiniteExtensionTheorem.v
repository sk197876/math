(** Whitney (1934), §12, pp. 71–73, the infinite-order case of
    Lemma 2 and Theorem I. The same partition defines the finite
    and infinite extensions. Increasing orders near the closed set
    give a difference flat to each fixed finite order. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearSealed
  MetricClosedBalls EuclideanClosedBallCompact PolynomialFunctions PolynomialRepresentations PolynomialTaylor
  SymmetricForms SymmetricOperatorNorm
  NormRegularity NormClassHigherUP NormClassHigherFields NormHigherDifferentialUP
  NormHigherDifferentialConstant NormHigherSymmetricFormUP InnerNearestUP
  UniformFunctionNormUP PartitionDerivativeBoundsUP PartitionDerivativeBoundsLaws EuclideanSmoothPartition
  WhitneyNearestCenters WhitneyModulusUP WhitneyFormBridge WhitneyExtensionFunction WhitneyExtensionInduction.
From Whitney1934 Require Import InfiniteExtensionCoefficientBounds InfiniteExtensionFunction
  InfiniteExtensionLocalTail InfiniteExtensionComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionTheorem.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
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
Variable A : set X.
Variable P : nat -> X -> PolynomialFunction E Y.
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).

Theorem whitney_1934_theorem_I_infinite :
  (forall p, is_whitney_jet_family NY p (P p) A) ->
  (forall p q a j, A a -> (j <= p <= q)%N -> coefficient (P p a) j a = coefficient (P q a) j a) ->
  exists g : E -> Y, norm_class_all_orders hN hNY setT g /\
    forall a p i, A a -> (i <= p)%N ->
      is_norm_higher_differential_form N (fun j => ev j) (fun j => ZN j) setT g i a (coefficient (P p a) i a).
Proof.
move=> jets consistent.
have closed_A : closed A := (jets 0%N).1.
case: (pselect (A !=set0))=> nonempty_A; last first.
  exists (fun _ => 0); split.
  - move=> k; exact: (norm_class_infinity_constant hN hNY (fun j => hZ j)
      (@whitney_whole_space_interior R m) 0 k).
  - by move=> a p i Aa _; exfalso; apply: nonempty_A; exists a.
have [xi nearest] := choice (whitney_nearest_point_exists closed_A nonempty_A).
have [Dmu [G [V [_ [norm_G [bounds_V partition_exists]]]]]] := federer_smooth_partition_exists (fun j => hW j).
have open_Phi : forall T, Phi T -> open T by move=> T ->; exact: closed_openC.
have [S [sigma [v [cover [partition [_ deriv_v]]]]]] := partition_exists Phi open_Phi.
have cap0 : 0 <= (129:R)^+m by rewrite exprn_ge0 ?ler0n.
have V0 := @partition_derivative_bounds_nonnegative R _ G V cap0
  (fun j => uniform_function_norm_nonnegative (norm_G j)) bounds_V.
pose K q := A `&` @metric_closed_ball R X (0:X) ((2:R)^+q).
have compact_K q : compact (K q).
  rewrite /K setIC; exact: compact_closedI (@euclidean_closed_metric_ball_compact R m 0 _) closed_A.
have sub_K q : K q `<=` A by move=> x [Ax _].
have [C coef_bounds] := choice (fun q => whitney_12_compact_coefficient_bound hNY (sub_K q) (compact_K q) (jets q)).
have C0 q : 0 <= C q := ltW (coef_bounds q).1.
have coef_bound q a i : A a -> N a <= (2:R)^+q -> (i<=q)%N ->
    (symmetric_operator_norm hN.1 NY (coefficient (P q a) i a) <= (C q)%:E)%E.
  move=> Aa near iq; apply: (coef_bounds q).2 _ _ _ iq.
  split=> //; by change (is_true (mdist (0:X) a <= (2:R)^+q)); rewrite inner_metric_distanceE sub0r inner_normN.
have degree q a : A a -> (polynomial_degree (P q a) <= q)%N := (jets q).2.1 a.
have [order local_tail] := @whitney_12_variable_order_local_tail R m Y NY hNY A closed_A nonempty_A xi nearest
  S sigma v V cover partition V0 (fun s x j w Ss Ux Dv => deriv_v s Ss j x w Ux Dv)
  P degree consistent C C0 coef_bound.
pose g := whitney_12_variable_order_extension P xi order partition.
have smooth_off := whitney_12_variable_order_smooth_off hNY P xi order partition closed_A.
have [DP [eval_DP diff_DP]] := whitney_polynomial_fields_exist hNY (fun j => hZ j).
have transfer p : norm_class_higher N NY (fun j => ev j) (fun j => ZN j) setT g p /\
    forall a i, A a -> (i <= p)%N ->
      is_norm_higher_differential_form N (fun j => ev j) (fun j => ZN j) setT g i a (coefficient (P p a) i a).
  pose f := whitney_extension (P p) xi partition.
  have [Df [diff_Df continuous_Df]] := norm_class_higher_fields hN hNY (fun j => hZ j)
    (whitney_extension_class_off hNY (fun j => hZ j) (fun j => hW j) (P p) xi partition closed_A p).
  have smooth_f := whitney_extension_class_higher hNY (fun j => hZ j) (fun j => hW j) closed_A nonempty_A
    (degree p) nearest cover V0 deriv_v eval_DP diff_DP (jets p).2.2 diff_Df continuous_Df.
  have f_forms a i : A a -> (i <= p)%N ->
      is_norm_higher_differential_form N (fun j => ev j) (fun j => ZN j) setT f i a (coefficient (P p a) i a).
    exact: (whitney_extension_boundary_forms hNY (fun j => hZ j) (fun j => hW j) closed_A nonempty_A
      (degree p) nearest cover V0 deriv_v eval_DP diff_DP (jets p).2.2 diff_Df).
  have same_value a : A a -> g a = f a.
    move=> Aa; rewrite /g /f (whitney_12_variable_order_on P xi order partition Aa) whitney_extension_on //.
    have eq0 := consistent 0%N p a 0%N Aa (ltac:(by rewrite leqnn leq0n)).
    pose u : {ffun 'I_0 -> E} := [ffun => 0].
    have eq_values := congr1 (fun F : @S_m R E Y 0%N => F [tuple u j | j<0]) eq0.
    by move: eq_values; rewrite -!eval_DP (diff_DP (P 0%N a) 0%N a).2 (diff_DP (P p a) 0%N a).2.
  have estimates i a e : (i <= p)%N -> A a -> 0 < e -> exists delta, 0 < delta /\
      forall u z, N u < delta -> (~` A) (a+u) ->
        has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) (~` A)
          (fun x => g x-f x) i (a+u) z -> ZN i z <= e*(N u)^+(p-i).
    move=> ip Aa e0; have [delta [delta0 near]] := local_tail p i ip a e Aa e0.
    exists delta; split=> // u z u_delta off actual.
    have eq_u : a+u-a = u by rewrite addrAC subrr add0r.
    have Ux : U (a+u) by rewrite whitney_union_complement.
    have dx : N (a+u-a) < delta by rewrite eq_u.
    have at_x : has_norm_higher_differential N (fun j => ev j) (fun j => ZN j) U
        (fun x => g x-f x) i (a+u) z by rewrite whitney_union_complement.
    by move: (near _ _ Ux dx at_x); rewrite eq_u.
  have [smooth_g derivatives] := whitney_12_transfer_finite_order hN hNY (fun j => hZ j)
    smooth_f (smooth_off p) same_value estimates.
  split; first exact: smooth_g.
  move=> a i Aa ip; have [z [diff_z values]] := f_forms a i Aa ip.
  by exists z; split; [exact: derivatives i a z ip Aa diff_z|exact: values].
exists g; split.
- by move=> p; exact: (transfer p).1.
- by move=> a p i Aa ip; exact: (transfer p).2 a i Aa ip.
Qed.

End InfiniteExtensionTheorem.
