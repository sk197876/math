(** Whitney (1934), §12, (12.1), pp. 71–72. Assign a finite
    Taylor polynomial to each partition centre using its distance
    to the closed set. These polynomials give a smooth sum on the
    complement and the prescribed value on the closed set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearSealed
  PolynomialFunctions NormClassHigherUP NormPartitionUnityUP EuclideanPartitionFamilyUP
  WhitneyExtensionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionFunction.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y N NY hN hNY).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y N NY hN hNY).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation eW i := (@ContinuousMultilinear.evaluation R i E R^o N abs hN hAbs).
Local Notation WN i := (@ContinuousMultilinear.norm R i E R^o N abs hN hAbs).
Variable A : set X.
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Variables (P : nat -> X -> PolynomialFunction E Y) (xi : X -> X) (order : R -> nat).
Variables (S : set X) (sigma : X -> R) (v : X -> X -> R).
Hypothesis partition : is_euclidean_partition_family (fun i => eW i) (fun i => WN i) Phi S sigma v.

Definition whitney_12_centre_polynomial (x : X) : PolynomialFunction E Y :=
  if pselect (A x) then P 0%N x else P (order (N (x-xi x))) (xi x).
Local Notation Q := whitney_12_centre_polynomial.

Definition whitney_12_variable_order_extension : X -> Y := whitney_extension Q id partition.
Local Notation g := whitney_12_variable_order_extension.

Lemma whitney_12_variable_order_on a : A a -> g a = P 0%N a a.
Proof.
move=> Aa.
rewrite /g whitney_extension_on // /Q.
by case: pselect.
Qed.

Lemma whitney_12_variable_order_smooth_off :
  closed A -> norm_class_infinity N NY (fun i => ev i) (fun i => ZN i) (~` A) g.
Proof.
move=> closed_A.
rewrite -(whitney_union_complement A) /g.
exact: (whitney_extension_class_off hNY
  (fun i => ContinuousMultilinear.laws i hN hNY)
  (fun i => ContinuousMultilinear.laws i hN hAbs) Q id partition closed_A).
Qed.

Theorem whitney_12_variable_order_sum x (F : {fset X}) : (~` A) x ->
  (forall s, s \in F -> S s) ->
  (forall s, S s -> s \notin F -> v s x = 0) ->
  (forall s, S s -> ~ A s) ->
  g x = \sum_(s <- F) v s x *: P (order (N (s-xi s))) (xi s) x.
Proof.
move=> outside selected vanish centres.
have Ux : U x by rewrite whitney_union_complement.
have inactive s : S s -> s \notin F -> whitney_summand Q id v s x = 0.
  by move=> Ss sF; rewrite /whitney_summand (vanish s Ss sF) scale0r.
rewrite /g (whitney_extension_sum_law partition Ux selected inactive).
apply: eq_big_seq=> s sF.
have polynomial_s : Q s = P (order (N (s-xi s))) (xi s).
  rewrite /Q.
  case: (pselect (A s))=> [As|outside_s]; last by [].
  by exfalso; exact: (centres s (selected s sF) As).
by rewrite /whitney_summand /= polynomial_s.
Qed.

End InfiniteExtensionFunction.
