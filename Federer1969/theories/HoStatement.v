(** MK2.tex (draft), Theorem 6.29 [thm:ho], l. 2750,
    the local quantitative form of Federer (1969), 5.2.15, pp. 554–558:
    the notation and the statement.

    - [ho_scaled_norm]: the scaled norm
      |v|_(oo,K) + t^delta h_delta(v|K) of MK2 mr:H:cited, l. 2290,
      with K = B(b, r).
    - [ho_legendre_set]: the set W(c, M) of MK2 def:ho:W, l. 2174.
      The infimum of the Legendre–Hadamard quotients exceeds c if and
      only if some c' > c bounds them from below; the latter form is
      used. By [elliptic_legendre_hadamard_equivalence]
      (EllipticLegendreSufficiency.v, Federer 5.2.3, p. 534) this is
      strong ellipticity with a bound c' > c.
    - [ho_gamma]: the recursion Gamma_1 = E,
      Gamma_p = Delta (Lambda (1 + Gamma_(p-1)))^((p+1)^2).
    - [ho_hypotheses]: hypotheses (i)–(vii) of thm:ho; the smallness
      condition (viii) is stated separately, since the homogeneous
      case replaces it.
    - [ho_statement]: conclusions (class), (Omega-s), (Omega-1),
      (Omega-rec) and (est), including the half-radius ball, and the
      homogeneous case (homog), conditional on nothing; the endpoint
      derives it from [federer_5_2_14_holds].

    Formal choices. The numbers alpha_p of (vi) are suprema of the
    operator norms of D^p G over Z; the statement takes any upper
    bounds alpha_p, which is equivalent since Gamma_q is increasing in
    Lambda and the smallness condition is monotone in alpha_3. The
    derivatives D^p f carry the operator norm of Federer 3.1.11,
    p. 219 (erratum p. 4), and Df the Euclidean norm of
    Hom(R^m, R^(n-m)); these are the norms of MK2 mr:H:cited. The
    conclusions (Omega-s), (Omega-1), (Omega-rec) are Federer's (8)–(10)
    on U(b, rho), in the form [federer_5_2_15_omega]. The constant
    eps depends on m, n, delta, c, M only and precedes q, so that the
    smallness threshold is independent of the order. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormRegularity NormHigherDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionSealed NormIteratedPartial
  SobolevHilbertDifferential CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm CoveringFamilyUP MetricClosedBalls RealPower
  MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP
  EuclideanLebesgueDimensions HolderConstant EllipticL2 EllipticSystemForms
  EuclideanRankOneInner FrozenSystemStatements RegularityStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoScaledNorm.
Variables (R : realType) (T W : metricType R) (N : W -> R).

(** Source for [ho_scaled_norm]: MK2 mr:H:cited, l. 2290, the
    quantity |v|_(oo,K) + t^delta h_delta(v|K), with the Hölder
    constant of Federer 5.2.1, p. 532. *)
Definition ho_scaled_norm (v : T -> W) (K : set T) (t delta : R) : \bar R :=
  (ereal_sup [set (N (v x))%:E | x in K] +
    (real_power t delta)%:E * holder_constant K v delta)%E.
End HoScaledNorm.

Section HoStatement.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation ZY :=
  (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ZNY :=
  (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZY :=
  (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation r1 := (@euclidean_rank_one_hom R m k).

(** Source for [ho_jet_metric]: the metric of the operator norm of
    Federer 3.1.11, p. 219 (erratum p. 4), on the space of j linear
    maps, used for h_delta(D^j f) in MK2 mr:H:cited, l. 2300. *)
Definition ho_jet_metric (j : nat) : metricType R :=
  real_norm_metric_space
    (continuous_multilinear_norm_is_norm GY (hZY j)).

(** Source for [ho_legendre_set]: MK2 def:ho:W, l. 2174: W(c, M), the
    forms whose Legendre–Hadamard infimum exceeds c and whose norm is
    less than M. *)
Definition ho_legendre_set (c M : R) (A : S_m H R^o 2) : Prop :=
  (exists c' : R, c < c' /\ forall (v : X) (y : Y),
    c' * NX v ^+ 2 * NY y ^+ 2 <= elliptic_form_value A (r1 v y) (r1 v y)) /\
  (symmetric_operator_norm GH.1 NS A < M%:E)%E.

(** Source for [ho_radius]: MK2 thm:ho, l. 2809,
    rho_p = rho (1/2 + 2^(-p)). *)
Definition ho_radius (rho : R) (p : nat) : R :=
  rho * (2^-1 + (2 ^+ p)^-1).

(** Source for [ho_lambda]: MK2 thm:ho, l. 2807,
    Lambda = max{1, rho} max{1, alpha_0, ..., alpha_(q+1)}. *)
Definition ho_lambda (rho : R) (alpha : nat -> R) (q : nat) : R :=
  Num.max 1 rho * \big[Num.max/1]_(p < q.+2) alpha p.

(** Source for [ho_lambda_zero]: MK2 thm:ho (homog), l. 2849,
    Lambda_0 = max{1, alpha_2, ..., alpha_(q+1)}. *)
Definition ho_lambda_zero (alpha : nat -> R) (q : nat) : R :=
  \big[Num.max/1]_(2 <= p < q.+2) alpha p.

(** Source for [ho_gamma]: MK2 thm:ho (est), l. 2836: Gamma_1 = E and
    Gamma_p = Delta (Lambda (1 + Gamma_(p-1)))^((p+1)^2) for p >= 2;
    the value at p = 0 is immaterial. *)
Fixpoint ho_gamma (Delta Lambda E : R) (p : nat) : R :=
  match p with
  | 0 => E
  | p1.+1 =>
    match p1 with
    | 0 => E
    | _.+1 =>
      Delta * (Lambda * (1 + ho_gamma Delta Lambda E p1)) ^+ (p1.+2 ^ 2)
    end
  end.

(** Source for [ho_derivative_sum]: MK2 thm:ho (est), l. 2840:
    the sum over 1 <= p <= q of rho^(p-1) times the scaled norm of
    D^p f on B(b, r) with weight rho, the differentials being those
    of f on U(b, rho). *)
Definition ho_derivative_sum (f : X -> Y) (b : T) (rho r delta : R)
    (q : nat) : \bar R :=
  (\sum_(1 <= p < q.+1)
    (rho ^+ p.-1)%:E *
      @ho_scaled_norm R T (ho_jet_metric p) (ZNY p)
        (regularity_jet hY (Bo b rho) f p : T -> ho_jet_metric p)
        (B b r) rho delta)%E.

(** Source for [ho_hypotheses]: MK2 thm:ho, hypotheses (i)–(vii),
    ll. 2754–2797, with W(c, M) of def:ho:W; alpha is any family of
    upper bounds for the operator norms of D^p G on Z, p <= q + 1. *)
Definition ho_hypotheses (c M : R) (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) (b : T)
    (rho : R) (Z : set P) (alpha : nat -> R) :=
  (2 <= q)%N /\
  @open (real_norm_metric_space GP) V /\ norm_class GP GS V G q.+1 /\
  @open NT U /\ norm_class GX GY U f 1%N /\
  (holder_constant [set x : T | U x] (D U f : T -> TH) delta < +oo)%E /\
  (forall x, U x -> V (regularity_lift U f x)) /\
  (forall theta : X -> Y, is_elliptic_system_test U theta ->
    is_measure_subset_integral (@euclidean_lebesgue_measure R m)
      [set x : T | U x]
      (real_total_integrand (fun x : T =>
        regularity_first V G ((0, theta x), D U theta x)
          (regularity_lift U f x))) 0%:E) /\
  (forall x, U x -> forall sigma tau : H,
    A x [tuple sigma; tau] =
      regularity_second V G ((0, 0), sigma) ((0, 0), tau)
        (regularity_lift U f x)) /\
  0 < rho /\ B b rho `<=` U /\ Z `<=` V /\
  (forall z w : P, Z z -> Z w -> forall s : R, 0 <= s <= 1 ->
    Z ((1 - s) *: z + s *: w)) /\
  (forall x, B b rho x -> Z (regularity_lift U f x)) /\
  (forall (p : nat) (w : P), (p <= q.+1)%N -> Z w ->
    ZNG p (regularity_integrand_jet V G p w) <= alpha p) /\
  (forall w : P, Z w -> exists Ups : S_m H R^o 2,
    ho_legendre_set c M Ups /\ forall sigma tau : H,
      Ups [tuple sigma; tau] =
        regularity_second V G ((0, 0), sigma) ((0, 0), tau) w).

(** Source for [ho_smallness]: MK2 thm:ho (viii), l. 2797:
    rho^delta alpha_3 h_delta(psi|B(b, rho)) <= eps. *)
Definition ho_smallness (eps : R) (V : set P) (U : set X) (f : X -> Y)
    (delta : R) (b : T) (rho : R) (alpha : nat -> R) :=
  ((real_power rho delta * alpha 3%N)%:E *
    holder_constant (B b rho)
      (regularity_lift U f : T -> real_norm_metric_space GP) delta
    <= eps%:E)%E.

(** Source for [ho_E]: MK2 thm:ho, l. 2805, E = |Df|_(oo,B(b,rho)) +
    rho^delta h_delta(Df|B(b, rho)). *)
Definition ho_E (U : set X) (f : X -> Y) (b : T) (rho delta : R) : \bar R :=
  @ho_scaled_norm R T TH NH (D U f : T -> TH) (B b rho) rho delta.

(** Source for [ho_conclusions]: MK2 thm:ho (class), (Omega-s),
    (Omega-1), (Omega-rec), ll. 2812–2834: f is of class q on
    U(b, rho) with h_delta(D^q f|K) < oo for compact K, and Federer's
    (8)–(10) hold on U(b, rho). *)
Definition ho_conclusions (q : nat) (V : set P) (G : P -> R^o)
    (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) (b : T) (rho : R) :=
  is_holder_jet_class hY (Bo b rho) f q delta /\
  exists Om : seq 'I_m -> X -> H,
    federer_5_2_15_omega q V G (Bo b rho) f A Om.

(** Source for [ho_statement]: MK2 thm:ho, ll. 2750–2851. For
    0 < c < M and 0 < delta < 1 there is eps > 0 such that for every
    q >= 2 there are Delta and Delta_0 (a function of Lambda_0) with:
    under (i)–(viii), (class)–(Omega-rec) and (est) on B(b, rho_q) and
    on B(b, rho/2); if G is independent of its first two variables,
    then Omega_(i) = 0, and under (i)–(vii), alpha_3 E <= eps and
    E <= 1, the same conclusions with the bound Delta_0(Lambda_0) E. *)
Definition ho_statement :=
  forall c M delta : R, 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps : R, 0 < eps /\
  forall q : nat, (2 <= q)%N ->
  exists (Delta : R) (Delta0 : R -> R),
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    exists E : R, ho_E U f b rho delta = E%:E /\
    (ho_smallness eps V U f delta b rho alpha ->
      ho_conclusions q V G f delta A b rho /\
      let Gamma := ho_gamma Delta (ho_lambda rho alpha q) E q in
      (ho_derivative_sum f b rho (ho_radius rho q) delta q <= Gamma%:E)%E /\
      (ho_derivative_sum f b rho (rho / 2) delta q <= Gamma%:E)%E) /\
    ((forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
      (forall (i : 'I_m) x (sigma : H), U x ->
        regularity_first V G ((0, sigma (@coordinate_basis R m i)), 0)
          (regularity_lift U f x) -
        regularity_second V G ((0, 0), sigma)
          ((@coordinate_basis R m i,
            regularity_partial hY U f [:: i] x), 0)
          (regularity_lift U f x) = 0) /\
      (alpha 3%N * E <= eps -> E <= 1 ->
        ho_conclusions q V G f delta A b rho /\
        let Gamma0 := Delta0 (ho_lambda_zero alpha q) * E in
        (ho_derivative_sum f b rho (ho_radius rho q) delta q
          <= Gamma0%:E)%E /\
        (ho_derivative_sum f b rho (rho / 2) delta q <= Gamma0%:E)%E)).
End HoStatement.
