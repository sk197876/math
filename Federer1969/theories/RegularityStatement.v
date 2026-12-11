(** Federer (1969), 5.2.15, pp. 554–555: the notation for the
    statement of the regularity theorem. The product space
    R^m x R^(n-m) x Hom(R^m, R^(n-m)) carries the product inner
    product of 1.7.11, p. 36, and the integrand G its actual
    differentials of 3.1.11, pp. 218–220. The map psi is
    psi(x) = [x, f(x), Df(x)]. The partial derivatives D_s are the
    ordered coordinate partials of 3.1.11, p. 223, whose first entry
    is the outermost derivative. The Hölder condition for D^j g on a
    compact set uses the Hilbert norm of 1.10.6, p. 49, on the space
    of j linear maps, as fixed in 5.2.1, p. 532.

    Divergence: in conclusion (8) of 5.2.15 the printed Hölder
    condition h_delta(D^(q-p) Omega_s | K) < oo is not asserted.
    It fails already for q = 2, m = n - m = 1: for
    G(x, y, l) = rho(x + l) + y^2/2 with rho of class 3, rho'' >= 1
    and rho''' not Hölder continuous, a solution f of the
    Euler-Lagrange equation rho''(x + f')(1 + f'') = f with
    f(0) = 1, f'(0) = 0 gives
    D Omega_(1)(x) = f'(x) - rho'''(x + f'(x)) (1 + f''(x)),
    which is not Hölder continuous near 0. The class q - p of
    Omega_s, which is all that the induction uses, is asserted. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormRegularity NormHigherDifferential
  ContinuousMultilinearSealed PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionSealed NormIteratedPartial
  SobolevHilbertDifferential CurrentMapDifferential SymmetricForms
  MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP
  EuclideanLebesgueDimensions HolderConstant EllipticL2 EllipticSystemForms
  FrozenSystemStatements.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HolderJetClass.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X W NX NW GX GW).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X W NX NW GX GW).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X W NX NW GX GW).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X W NX NW GX GW).

(** Source for [regularity_jet]: the j-th differential D^j g of
    Federer 3.1.11, pp. 218–219, as used in 5.2.1, p. 532, and
    5.2.15, p. 554. Its value outside the domain is immaterial. *)
Definition regularity_jet (U : set X) (g : X -> W) (j : nat) : X -> Z j :=
  @PartialFunctionExtension.value X (Z j)
    (@norm_higher_differential R X W NX NW GX GW Z ev ZN hZ U g j) 0.

(** Source for [regularity_jet_length]: the Hilbert norm of 1.10.6,
    p. 49, on the space of j linear maps, Federer 5.2.1, p. 532. *)
Definition regularity_jet_length (j : nat) (z : Z j) : R :=
  sobolev_hilbert_differential_length hC (@coordinate_basis R m) (ev j) z.

(** Source for [is_holder_jet_class]: Federer 5.2.15(7), p. 554:
    g is of class j on U and h_delta(D^j g | K) < oo for every
    compact subset K of U. The metric on the space of j linear maps
    is that of any inner product with the Hilbert norm of 1.10.6;
    the norm determines the metric. *)
Definition is_holder_jet_class (U : set X) (g : X -> W) (j : nat)
    (delta : R) :=
  norm_class GX GW U g j /\
  exists (B : Z j -> Z j -> R) (hB : is_inner_product B),
    (forall z, inner_norm hB z = regularity_jet_length z) /\
    forall K : set T, compact K -> K `<=` U ->
      (holder_constant K (regularity_jet U g j : T -> inner_metric_space hB)
        delta < +oo)%E.

(** Source for [regularity_partial]: the ordered coordinate partial
    D_s g of Federer 3.1.11, p. 223, used in 5.2.15(8)–(10),
    p. 554. The first entry of s is the outermost derivative. *)
Definition regularity_partial (U : set X) (g : X -> W) (s : seq 'I_m) :
    X -> W :=
  @PartialFunctionExtension.value X W (norm_iterated_partial GW U g s) 0.
End HolderJetClass.

Section RegularityStatement.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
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
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_integrand_jet]: the differentials D^j G
    of the integrand G : V -> R, Federer 5.2.15(2), p. 554, with the
    differentials of 3.1.11, pp. 218–219. *)
Definition regularity_integrand_jet (V : set P) (G : P -> R^o) (j : nat) :
    P -> ZG j :=
  @PartialFunctionExtension.value P (ZG j)
    (@norm_higher_differential R P R^o NP NS GP GS ZG evG ZNG hZG V G j) 0.

(** Source for [regularity_first]: the value <w, DG(z)> in Federer
    5.2.15(4) and (9), p. 554. *)
Definition regularity_first (V : set P) (G : P -> R^o) (w z : P) : R :=
  evG 1%N [ffun j => tnth [tuple w] j] (regularity_integrand_jet V G 1 z).

(** Source for [regularity_second]: the value
    <w1 o w2, D^2 G(z)> in Federer 5.2.15(5) and (9), p. 554. *)
Definition regularity_second (V : set P) (G : P -> R^o) (w1 w2 z : P) : R :=
  evG 2%N [ffun j => tnth [tuple w1; w2] j] (regularity_integrand_jet V G 2 z).

(** Source for [regularity_lift]: psi(x) = [x, f(x), Df(x)] in
    Federer 5.2.15(3), p. 554. *)
Definition regularity_lift (U : set X) (f : X -> Y) (x : X) : P :=
  ((x, f x), D U f x).

(** Source for [federer_5_2_14_holds]: the assertion of Federer
    5.2.14, p. 552, for all admissible c, M and delta, in the form
    of [federer_5_2_14_conclusion]. *)
Definition federer_5_2_14_holds :=
  forall c M delta : R, 0 < c -> c <= M -> 0 < delta -> delta < 1 ->
  exists eps Gamma : R,
    0 < eps /\ @federer_5_2_14_conclusion R m k c M delta eps Gamma.

(** Source for [federer_5_2_15_hypotheses]: hypotheses (1)–(6) of
    Federer 5.2.15, p. 554. The integral in (4) exists and is zero.
    The test functions D(U, R^(n-m)) are those of 4.1.1, pp. 344–345. *)
Definition federer_5_2_15_hypotheses (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :=
  (2 <= q)%N /\
  @open (real_norm_metric_space GP) V /\ norm_class GP GS V G q.+1 /\
  @open NT U /\ norm_class GX GY U f 1%N /\ 0 < delta /\ delta < 1 /\
  (holder_constant [set x : T | U x] (D U f : T -> TH) delta < +oo)%E /\
  (forall x, U x -> V (regularity_lift U f x)) /\
  (forall theta : X -> Y, is_elliptic_system_test U theta ->
    is_measure_subset_integral mu [set x : T | U x]
      (real_total_integrand (fun x : T =>
        regularity_first V G ((0, theta x), D U theta x)
          (regularity_lift U f x))) 0%:E) /\
  (forall x, U x -> forall sigma tau : H,
    A x [tuple sigma; tau] =
      regularity_second V G ((0, 0), sigma) ((0, 0), tau)
        (regularity_lift U f x)) /\
  (forall x, U x -> is_strongly_elliptic_form (A x)).

(** Source for [federer_5_2_15_omega]: conclusions (8)–(10) of
    Federer 5.2.15, p. 554, for a family Omega indexed by the
    sequences s in Xi(m, p), 1 <= p <= q - 1; the Hölder condition
    on D^(q-p) Omega_s is omitted (see the header). The pairing
    (Omega_s, D theta)_U is that of 5.2.1, p. 532. In (10) the value
    <DD_s f(x) o sigma, D_i A(x)> is the partial derivative D_i at x
    of y |-> <DD_s f(x) o sigma, A(y)>. *)
Definition federer_5_2_15_omega (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (A : X -> S_m H R^o 2)
    (Om : seq 'I_m -> X -> H) :=
  let Ds := regularity_partial hY U f in
  (forall s : seq 'I_m, (1 <= size s <= q.-1)%N ->
    norm_class GX GH U (Om s) (q - size s) /\
    forall theta : X -> Y, is_elliptic_system_test U theta ->
      exists a : R,
        is_elliptic_energy U A (D U (Ds s)) (D U theta) a /\
        elliptic_l2_pairing (measure_restrict mu [set x : T | U x]) Q
          (Ht (Om s)) (Ht (D U theta)) a%:E) /\
  (forall (i : 'I_m) x (sigma : H), U x ->
    Q (Om [:: i] x) sigma =
      regularity_first V G ((0, sigma (e i)), 0) (regularity_lift U f x) -
      regularity_second V G ((0, 0), sigma) ((e i, Ds [:: i] x), 0)
        (regularity_lift U f x)) /\
  (forall (s : seq 'I_m) (i : 'I_m) x (sigma : H),
    (1 <= size s <= q - 2)%N -> U x ->
    Q (Om (rcons s i) x) sigma =
      Q (regularity_partial hH U (Om s) [:: i] x) sigma -
      regularity_partial hS U
        (fun y => (A y [tuple D U (Ds s) x; sigma] : R^o)) [:: i] x).

(** Source for [federer_5_2_15_statement]: Federer 5.2.15, p. 554.
    Under (1)–(6), f is of class q with h_delta(D^q f | K) < oo for
    every compact subset K of U, conclusion (7), and there are maps
    Omega_s with (8)–(10). *)
Definition federer_5_2_15_statement :=
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (delta : R) (A : X -> S_m H R^o 2),
    federer_5_2_15_hypotheses q V G U f delta A ->
    is_holder_jet_class hY U f q delta /\
    exists Om : seq 'I_m -> X -> H, federer_5_2_15_omega q V G U f A Om.
End RegularityStatement.
