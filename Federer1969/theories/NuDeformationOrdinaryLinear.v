(** Federer (1969), 4.2.26, p. 431. The original cubical
    operations in 4.2.9 preserve linear combinations at the
    selected translation whenever the involved currents are
    admissible. In particular they preserve actual multiples
    of nu in the paired integral approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  AdmissibleDeformationUP AdmissibleDeformationPushforwardValue
  AdmissibleDeformationChainValue DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  NuDeformationOperatorLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationOrdinaryLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation weight k a := (@deformation_weight R n k a).
Local Notation g i a := (@deformation_map R n i a).
Local Notation push k i a p := (@deformation_push R h2 n k i a p).
Local Notation step k i a p := (@deformation_step R h2 n k i a p).
Local Notation chain k a p := (@deformation_chain R h2 n k a p).
Local Notation admissible k a p :=
  (@is_admissible_current R h2 n (weight k a) p).
Hypothesis hn : (0 < n)%N.

(** Source for [nu_deformation_push_linear]: the operation
    (g_i)#v_k of 4.2.9, p. 407, is linear on the admissible
    data used in Federer 4.2.26, p. 431. *)
Lemma nu_deformation_push_linear k i a p (c : R) (T S : C p) :
  (k <= n)%N -> (k <= i)%N -> (i <= n.+1)%N ->
  admissible k a p T -> admissible k a p S -> admissible k a p (c *: T + S) ->
  push k i a p (c *: T + S) = c *: push k i a p T + push k i a p S.
Proof.
move=> hk hki hi hT hS hTS.
have hf := @deformation_map_admissible R n k i a hn hk hki hi.
rewrite (deformation_push_eq hf hT) (deformation_push_eq hf hS)
  (deformation_push_eq hf hTS).
exact: (@nu_admissible_pushforward_linear R h2 n n p (weight k a)
  (@deformation_weight_admissible R n k a) (g i a) hf c T S
  (admissible_current_degree hT) (admissible_current_degree hS)
  (admissible_current_degree hTS)).
Qed.

(** Source for [nu_deformation_step_linear]: the homotopy step
    in the proof of 4.2.9, p. 407, is linear on the admissible
    data of Federer 4.2.26, p. 431. *)
Lemma nu_deformation_step_linear k i a p (c : R) (T S : C p) :
  (k <= n)%N -> (k <= i)%N -> (i <= n)%N ->
  admissible k a p T -> admissible k a p S -> admissible k a p (c *: T + S) ->
  step k i a p (c *: T + S) = c *: step k i a p T + step k i a p S.
Proof.
move=> hk hki hi hT hS hTS.
have hf := @deformation_map_admissible R n k i a hn hk hki (leqW hi).
have hg := @deformation_map_admissible R n k i.+1 a hn hk (leqW hki) hi.
rewrite (deformation_step_eq hf hg hT) (deformation_step_eq hf hg hS)
  (deformation_step_eq hf hg hTS).
exact: (@nu_admissible_chain_linear R h2 n n p (weight k a)
  (@deformation_weight_admissible R n k a) (g i a) (g i.+1 a) hf hg c T S
  (admissible_current_degree hT) (admissible_current_degree hS)
  (admissible_current_degree hTS)).
Qed.

(** Source for [nu_deformation_chain_linear]: the finite sum
    of homotopy steps in 4.2.9, p. 407, preserves linear
    combinations for Federer 4.2.26, p. 431. *)
Lemma nu_deformation_chain_linear k a p (c : R) (T S : C p) :
  (k <= n)%N ->
  admissible k a p T -> admissible k a p S -> admissible k a p (c *: T + S) ->
  chain k a p (c *: T + S) = c *: chain k a p T + chain k a p S.
Proof.
move=> hk hT hS hTS.
rewrite /deformation_chain scaler_sumr -big_split.
apply: eq_big_nat => i /andP [hki hi].
exact: (nu_deformation_step_linear hk hki hi hT hS hTS).
Qed.
End NuDeformationOrdinaryLinear.
