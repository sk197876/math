(** Federer (1969), 5.2.13, p. 551, and 5.2.14, p. 552. The
    statements of the existence lemma 5.2.13, used as a hypothesis,
    and of the Hölder estimate 5.2.14 for solutions of systems with
    Hölder coefficients. The norm of a symmetric two-form is the
    operator norm of 1.10.5, p. 47; the condition
    R^δ h_δ(A) ≤ ε is stated through the equivalent Hölder bound
    with constant ε R^-δ, as in 5.2.1, p. 532. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP
  NormRegularity CurrentMapDifferential SymmetricForms SymmetricOperatorNorm
  CoveringFamilyUP MetricClosedBalls PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions RealPower HolderConstant EllipticL2
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FrozenSystemStatements.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht := (fun g : X -> H =>
  partial_function_total (fun x : T => (g x : TH))).

(** Source for [elliptic_coefficient_holder_bound]: Federer 5.2.1,
    p. 532, the Hölder condition with constant [h] for a field of
    symmetric two-forms, measured by the norm of 1.10.5, p. 47,
    as in the hypothesis R^δ h_δ(A) ≤ ε of 5.2.14, p. 552. *)
Definition elliptic_coefficient_holder_bound (S : set T)
    (A : X -> S_m H R^o 2) (delta h : R) :=
  0 <= h /\ forall x y : T, S x -> S y ->
    (symmetric_operator_norm GH.1 NS (A x - A y)%R <=
      (h * real_power (mdist x y) delta)%:E)%E.

(** Source for [federer_5_2_13_property]: the property of the
    number γ asserted in Federer 5.2.13, p. 551, for given
    m, n = m + k, c, M and δ. The pairing (η, Dθ)_{b,ρ} is the
    ball pairing of 5.2.1, p. 532, and |DF| is the square norm
    on the whole space. *)
Definition federer_5_2_13_property (c M delta gamma : R) :=
  forall (Up : S_m H R^o 2) (b : T) (rho : R) (eta : X -> H),
    is_strong_ellipticity_bound Up c ->
    (symmetric_operator_norm GH.1 NS Up <= M%:E)%E ->
    0 < rho ->
    (holder_constant (metric_closed_ball b rho) (eta : T -> TH) delta
      < +oo)%E ->
    exists F : X -> Y,
      norm_class (inner_norm_real_norm hX)
        (inner_norm_real_norm (@euclidean_inner_productP R k)) setT F 1%N /\
      (holder_constant setT (D setT F : T -> TH) delta <=
        gamma%:E * holder_constant (metric_closed_ball b rho)
          (eta : T -> TH) delta)%E /\
      (elliptic_l2_norm mu (Ht (D setT F)) <=
        (2 ^+ m.+1 / c)%:E * elliptic_ball_l2_norm b rho (Ht eta))%E /\
      forall theta : X -> Y,
        is_elliptic_system_test (metric_open_ball b rho) theta ->
        exists a : R,
          is_elliptic_energy (metric_open_ball b rho) (fun _ => Up)
            (D setT F) (D (metric_open_ball b rho) theta) a /\
          elliptic_ball_l2_pairing Q b rho (Ht eta)
            (Ht (D (metric_open_ball b rho) theta)) a%:E.

(** Source for [federer_5_2_14_conclusion]: the property of the
    numbers ε and Γ asserted in Federer 5.2.14, p. 552, for given
    m, n = m + k, c, M and δ. The map f is of class 1 on U(b,R),
    and Df is its differential there. *)
Definition federer_5_2_14_conclusion (c M delta eps Gamma : R) :=
  forall (b : T) (R0 : R) (f : X -> Y) (Om : X -> H)
      (A : X -> S_m H R^o 2),
    0 < R0 ->
    norm_class (inner_norm_real_norm hX)
      (inner_norm_real_norm (@euclidean_inner_productP R k))
      (metric_open_ball b R0) f 1%N ->
    (holder_constant (metric_open_ball b R0)
      (D (metric_open_ball b R0) f : T -> TH) delta < +oo)%E ->
    (holder_constant (metric_closed_ball b R0) (Om : T -> TH) delta
      < +oo)%E ->
    (exists h, real_power R0 delta * h <= eps /\
      elliptic_coefficient_holder_bound (metric_closed_ball b R0) A delta h) ->
    is_strong_ellipticity_bound (A b) c ->
    (symmetric_operator_norm GH.1 NS (A b) <= M%:E)%E ->
    (forall theta : X -> Y,
      is_elliptic_system_test (metric_open_ball b R0) theta ->
      exists a : R,
        is_elliptic_energy (metric_open_ball b R0) A
          (D (metric_open_ball b R0) f) (D (metric_open_ball b R0) theta) a /\
        elliptic_ball_l2_pairing Q b R0 (Ht Om)
          (Ht (D (metric_open_ball b R0) theta)) a%:E) ->
    forall r, 0 < r -> r < R0 ->
      ((real_power (R0 - r) (m%:R / 2 + delta))%:E *
        holder_constant (metric_closed_ball b r)
          (D (metric_open_ball b R0) f : T -> TH) delta <=
       Gamma%:E * (elliptic_ball_l2_norm b R0
          (Ht (D (metric_open_ball b R0) f)) +
        (real_power R0 (m%:R / 2 + delta))%:E *
          holder_constant (metric_closed_ball b R0) (Om : T -> TH) delta))%E.
End FrozenSystemStatements.
