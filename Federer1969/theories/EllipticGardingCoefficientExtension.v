(** Federer (1969), 5.2.3, pp. 534–535: extend the
    coefficients by one fixed value for the integral in
    the centre variable. The original values on U, and
    the Borel measurability of each evaluation, suffice. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormOpenPreimage NormClassOneUP
  NormClassZeroArithmetic NormDifferentialUP NormBoundedLinearTopology
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  InnerNormTopologyAdapters ScalarNormExtendedEmbedding RealMetricBackground
  BorelFamilyBasic TopologicalBorel BorelFunctionUP
  PartialFunctionBasic PartialZeroExtension PartialFunctionExtensionSealed
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticCoefficientContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CoefficientExtension.
Variable R : realType.
Variables X H : lmodType R.
Variable NX : X -> R.
Hypothesis GX : is_real_norm NX.
Variable N : H -> R.
Hypothesis GH : is_real_norm N.
Local Notation XT := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation MT := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation F := (S_m H R^o 2).
Local Notation NR := (fun z : R^o => `|z|).
Variable U : set X.
Variable A : X -> F.
Variable A0 : F.

(** Source for [elliptic_coefficient_extension]: fixed
    outside values for the whole-space averaging on p. 535
    of Federer 5.2.3. The test and radius keep all terms
    that use A in its original domain U. *)
Definition elliptic_coefficient_extension : X -> F :=
  @PartialFunctionExtension.value X F
    (partial_function_zero_extension A0 U (partial_function_total A)) A0.

(** Source for [elliptic_coefficient_extension_on]: original
    coefficient values in the averaging in Federer
    5.2.3, p. 535. *)
Lemma elliptic_coefficient_extension_on x :
  U x -> elliptic_coefficient_extension x = A x.
Proof.
move=> hx.
apply: (@PartialFunctionExtension.laws X F
  (partial_function_zero_extension A0 U (partial_function_total A)) A0 x (A x)).
apply/partial_function_zero_extension_graph; left; by split.
Qed.

(** Source for [elliptic_coefficient_extension_off]: the
    arbitrary fixed coefficient outside the original domain
    in the centre integral of Federer 5.2.3, p. 535. *)
Lemma elliptic_coefficient_extension_off x :
  ~ U x -> elliptic_coefficient_extension x = A0.
Proof.
move=> hx.
apply: (@PartialFunctionExtension.laws X F
  (partial_function_zero_extension A0 U (partial_function_total A)) A0 x A0).
apply/partial_function_zero_extension_graph; right; by split.
Qed.

(** Source for [elliptic_coefficient_extension_evaluation_borel]:
    Borel scalar coefficients for the product integrand
    used in Federer 5.2.3, p. 535, with the norm continuity
    required on p. 534. *)
Theorem elliptic_coefficient_extension_evaluation_borel (C : R) :
  @open XT U -> 0 <= C ->
  (forall x, U x -> (symmetric_operator_norm GH.1 NR (A x) <= C%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  forall v w, is_borel_function (fun x : XT => (elliptic_form_value
    (elliptic_coefficient_extension x) v w : M)).
Proof.
move=> hO hC hBound hA v w W hW.
have hU x (hx : U x) : norm_domain_interior NX U x :=
  (@norm_domain_interior_neighbourhood R X NX GX U x).2 (open_nbhs_nbhs (conj hO hx)).
have hV (z : H) : norm_class_zero NX N U (fun _ : X => z) :=
  @norm_class_zero_constant R X H NX N GH U z hU.
pose s x := elliptic_form_value (A x) v w.
pose t x := elliptic_form_value (elliptic_coefficient_extension x) v w.
pose s0 := elliptic_form_value A0 v w.
have hS : norm_class_zero NX NR U s :=
  @elliptic_coefficient_energy_continuous R X H NX N GH U A C (fun _ => v) (fun _ => w)
    hC hBound hA (hV v) (hV w).
pose WN := (fun r : MT => (r : M)) @^-1` W.
have hWN : @open MT WN.
  exact: ((@continuousP MT M (fun r : MT => (r : M))).1
    (@scalar_norm_real_identity_continuous R) W hW).
pose B := [set x : XT | U x /\ W (s x)].
have hB : @open XT B :=
  @norm_class_zero_open_preimage R X R^o NX NR GX (@scalar_absolute_value_norm R)
    U WN s hS hWN.
have hTon x (hx : U x) : t x = s x.
  by rewrite /t /s (elliptic_coefficient_extension_on hx).
have hToff x (hx : ~ U x) : t x = s0.
  by rewrite /t /s0 (elliptic_coefficient_extension_off hx).
change (borel_set [set x : XT | W (t x)]).
case: (pselect (W s0))=> hW0.
- have hE : [set x : XT | W (t x)] = B `|` (~` U).
    apply/seteqP; split=> x.
    + case: (pselect (U x))=> hx hTx; last by right.
      left; split=> //.
      change (W (t x)) in hTx.
      by rewrite (hTon x hx) in hTx.
    + case=> [[hx hSx]|hx]; change (W (t x)).
      * by rewrite (hTon x hx).
      * by rewrite (hToff x hx).
  rewrite hE.
  apply: (borel_family_binary_union (borel_sets_family XT)).
  + exact: open_borel_set hB.
  + exact: borel_set_complement (open_borel_set hO).
have hE : [set x : XT | W (t x)] = B.
  apply/seteqP; split=> x.
  - case: (pselect (U x))=> hx ht; change (W (t x)) in ht.
    + split=> //; by rewrite (hTon x hx) in ht.
    + exfalso; apply: hW0.
      by rewrite (hToff x hx) in ht.
  - move=> [hx hSx]; change (W (t x)).
    by rewrite (hTon x hx).
by rewrite hE; exact: open_borel_set hB.
Qed.
End CoefficientExtension.
