(** Federer (1969), 4.5.8, p. 481: the value S(Y_{n+1} ^ p^# phi).
    The form Y_{n+1} ^ p^# phi has no compact support, and Federer
    evaluates S on it through the extension of 4.1.5, p. 349, and
    4.1.7, p. 357 ("S(Y_{n+1} ^ p^# phi) = (S restricted Y_{n+1})
    p^# phi").  Writing phi = f DY_1 ^ ... ^ DY_n on R^n, one has
    Y_{n+1} ^ p^# phi = (f o p) DY_1 ^ ... ^ DY_n ^ Y_{n+1}, hence
    S(Y_{n+1} ^ p^# phi) = Q(f o p) for the 0-current
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1} (4.1.7, p. 355).  We
    define the extension Q(g) = int <Q->(x), g(x)> d||Q|| x of a
    representable 0-current to a real function g on R^{n+1} whenever
    this integral exists.  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  ExteriorGrading CurrentCoefficientNorms CurrentMultivectorDual
  MultivectorDualUP MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentZeroCovectorMaps PartialFunctionUP ExtendedRealOrderTopology
  MeasureIntegralUP SummableRealFunctionUP MeasureIntegralUniqueness
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopFunctional.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).

(** Source for [normal_top_density]: the orienting density P-> of a
    current P representable by integration, with ||P|| ^ P-> = P,
    Federer 4.1.7, p. 357 (4.1.5, p. 349); 0 if P is not
    representable.  Definition, used for the extension of 4.5.8,
    p. 481. *)
Definition normal_top_density m (P : C m) : UT -> exterior_power X m :=
  if pselect (rep m P) is left hP then
    @NormalisedCurrent.auxiliary_density R h2 (n + 1) m setT hU P hP
  else fun _ => 0.

(** Source for [normal_top_extension]: the value
    Q(g) = int <Q->(x), g(x)> d||Q|| x of a 0-current Q at a real
    function g, which extends Q from D^0(R^{n+1}) as in Federer 4.1.5,
    p. 349, and 4.1.7, p. 357; it gives S(Y_{n+1} ^ p^# phi) in 4.5.8,
    p. 481.  Definition (0 where the integral does not exist). *)
Definition normal_top_extension (Q : C 0) (g : UT -> R) : R :=
  xget 0 [set a : R | is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x => ed 0 (normal_top_density Q x)
      (zf (g x)))) a%:E].

(** Source for [normal_top_extension_value]: if the integral
    int <Q->(x), g(x)> d||Q|| x exists and equals a, then Q(g) = a,
    Federer 4.1.5, p. 349 (uniqueness of integrals, 2.4.2), as used in
    4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_extension_value (Q : C 0) (g : UT -> R) (a : R) :
  is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x => ed 0 (normal_top_density Q x)
      (zf (g x)))) a%:E ->
  normal_top_extension Q g = a.
Proof.
move=> ha; rewrite /normal_top_extension.
have hx := xgetPex 0 (ex_intro (fun b : R => is_measure_integral
  (normal_top_variation Q) (real_total_integrand (fun x =>
    ed 0 (normal_top_density Q x) (zf (g x)))) b%:E) a ha).
by have [] := measure_integral_unique hx ha.
Qed.

End NormalTopFunctional.
