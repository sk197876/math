(** Federer (1969), 4.2.2, p. 397: u admissible functions and
    u admissible currents.  The source is the whole space R^n, written
    as the full open set; the domain of an admissible function is the
    open set W = {x : u(x) > 0}.  Federer's integrals ||T||(u^-m) are
    upper integrals of the total real function ((u x)^-1)^+m, where
    0^-1 = 0 in mathcomp; this value on {u = 0} is irrelevant because
    ||T||{u = 0} = 0 is part of the definition. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity NormBoundedLinearTopology NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP
  CurrentCompactMajorantApproximationUP MeasureIntegralBounds
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationWeights.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).

(** Source for [is_admissible_weight]: the standing hypothesis of
    Federer 4.2.2, p. 397: u maps R^n into {r : 0 <= r < oo} and is
    Lipschitzian. *)
Definition is_admissible_weight (u : X -> R) : Prop :=
  (forall x, 0 <= u x) /\ @is_metric_lipschitz R XT (real_line_metric R) setT u.

(** Source for [admissible_domain]: the set R^n cap {x : u(x) > 0},
    the domain of a u admissible function, Federer 4.2.2, p. 397. *)
Definition admissible_domain (u : X -> R) : set X := [set x | 0 < u x].

(** Source for [admissible_weight_power]: the function u^-p of
    Federer 4.2.2, p. 397, as a total real function. *)
Definition admissible_weight_power (u : X -> R) (p : nat) (x : X) : R :=
  ((u x)^-1) ^+ p.

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.

(** Source for [admissible_weight_continuous]: a Lipschitzian weight is
    continuous, supporting Federer 4.2.2, p. 397. *)
Lemma admissible_weight_continuous :
  continuous (u : XT -> real_line_metric R).
Proof.
exact: metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hu.2).
Qed.

(** Source for [admissible_domain_open]: the domain {u > 0} is open,
    Federer 4.2.2, p. 397. *)
Lemma admissible_domain_open : @open XT (admissible_domain u).
Proof.
exact: ((@continuousP XT (real_line_metric R) _).1 admissible_weight_continuous
  _ (@open_gt R 0)).
Qed.

(** Source for [admissible_domain_interior]: the open domain {u > 0}
    in the interior form used by the current spaces, Federer 4.2.2,
    p. 397. *)
Lemma admissible_domain_interior x :
  admissible_domain u x -> norm_domain_interior NX (admissible_domain u) x.
Proof.
move=> hx; apply: (norm_domain_interior_neighbourhood hNX _ x).2.
by move: admissible_domain_open; rewrite openE; apply.
Qed.
End AdmissibleDeformationWeights.

Section AdmissibleDeformationFunctions.
Variable R : realType.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R k))).

(** Source for [is_admissible_function]: the definition of a u
    admissible function f : R^n cap {u > 0} -> R^k, Federer 4.2.2,
    p. 397: f is locally Lipschitzian, f maps bounded sets onto bounded
    sets, and ||Df(x)|| <= 1/u(x) for L^n almost all x in dmn f.  The
    map is total on R^n; only its values on {u > 0} matter. *)
Definition is_admissible_function (u : X -> R) (f : X -> Y) : Prop :=
  [/\ @is_locally_metric_lipschitz R XT YT (admissible_domain u) f,
    (forall c : R, exists d : R, forall x,
      admissible_domain u x -> NX x <= c -> NY (f x) <= d) &
    @is_current_ae_differential_majorant R n k (admissible_domain u) f
      (fun x => ((u x)^-1 : R^o))].
End AdmissibleDeformationFunctions.

Section AdmissibleDeformationCurrents.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun m => @current_space R h2 n Full hFull m).
Variable u : X -> R.

(** Source for [admissible_weight_integral]: the integral ||T||(u^-p)
    of Federer 4.2.2, p. 397, as the upper integral against the
    variation measure of T. *)
Definition admissible_weight_integral m (T : C m)
    (hT : @is_integration_representable_current R h2 n m Full hFull T)
    (p : nat) : \bar R :=
  measure_upper_integral (@NormalisedCurrent.measure R h2 n m Full hFull T hT)
    (real_total_integrand
      (fun z : UT => admissible_weight_power u p (set_val z))).

(** Source for [is_admissible_degree_current]: the conditions
    T in N_m(R^n), ||T||{u = 0} = 0 and ||T||(u^-m) < oo of Federer
    4.2.2, p. 397.  The measure conditions are stated for every
    representability witness. *)
Definition is_admissible_degree_current m (T : C m) : Prop :=
  @is_normal_current R h2 n Full hFull m T /\
  forall hT : @is_integration_representable_current R h2 n m Full hFull T,
    @NormalisedCurrent.measure R h2 n m Full hFull T hT
      [set z : UT | u (set_val z) = 0] = 0%E /\
    (admissible_weight_integral hT m < +oo)%E.

(** Source for [is_admissible_current]: the definition of an m
    dimensional u admissible current, Federer 4.2.2, p. 397: the
    conditions on T and either m = 0 or ||dT||{u = 0} = 0 and
    ||dT||(u^(1-m)) < oo. *)
Definition is_admissible_current m : C m -> Prop :=
  match m as d return C d -> Prop with
  | 0%N => fun T => is_admissible_degree_current T
  | j.+1 => fun T => is_admissible_degree_current T /\
      is_admissible_degree_current (@current_boundary R h2 n j Full hFull T)
  end.

(** Source for [admissible_current_degree]: an admissible current
    satisfies the conditions on T itself, Federer 4.2.2, p. 397. *)
Lemma admissible_current_degree m (T : C m) :
  is_admissible_current T -> is_admissible_degree_current T.
Proof. by case: m T => [|j] T //= []. Qed.
End AdmissibleDeformationCurrents.
