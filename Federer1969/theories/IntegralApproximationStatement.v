(** Federer (1969), 4.2.20, p. 417, and 4.2.21, p. 418: the statements
    of the approximation theorem and of its corollary, as propositions.
    Nothing is proved here.
    Printed statement of 4.2.20.  "Whenever T in I_m(R^n) and eps > 0
    there exist
      P in P_m(R^n) with spt P c {x : dist(x, spt T) <= eps}
    and a diffeomorphism f of class 1 mapping R^n onto R^n such that
      N(P - f# T) <= eps,  Lip(f) <= 1 + eps,  Lip(f^-1) <= 1 + eps,
      |f(x) - x| <= eps for x in R^n,  f(x) = x if dist(x, spt T) >= eps."
    Printed statement of 4.2.21.  "If T in I_m(R^n), rho > 0, K is a
    compact subset of R^n and spt T c Int K, then there exists
      P in P_m(R^n) with F_K(P - T) <= rho,  N(P) <= N(T) + rho."
    Here F_K is the script F_K of 4.1.24, p. 382.
    Formal reading.  As in the statement of 4.2.19
    (PolyhedralStraighteningStatement.v): the currents are those of the
    whole space R^n; P_m is the group of integral polyhedral chains of
    4.1.22, p. 379; N is [current_normal_mass] of 4.1.7, p. 358, so that
    N(X) = M(X) in degree 0; the diffeomorphism is that of 3.1.18,
    p. 229, with inverse h = f^-1; Lip(f) <= L means |f(x) - f(y)| <=
    L |x - y| for all x, y; f# is the flat Lipschitz image of 4.1.14,
    p. 371, for every choice of its proof arguments; {x : dist(x, A) <= r}
    is [euclidean_closed_support_tube A r]; dist(x, spt T) >= eps means
    |x - a| >= eps for every a in spt T.  In 4.2.21, K is a compact subset
    of R^n ([smooth_compact_set]), spt T c Int K means that every point of
    spt T is an interior point of K, and F_K(P - T) <= rho means that
    P - T belongs to the script F_(m,K)(R^n) of 4.1.24, p. 381, and that
    its integral flat size of 4.1.24, p. 382, is at most rho. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentMassSealed FlatCurrentsUP
  NormalCurrentsUP IntegralCurrentClassesUP PolyhedralCurrentUnion
  IntegralFlatSizeSealed EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralApproximationConclusions.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation U := (fun _ : X => True).
Variable hU : forall x : X, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation flat p T := (@is_flat_current R h2 n p U hU T).
Local Notation N p T := (@current_normal_mass R h2 n U hU p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [integral_approximation_conclusions]: the conclusions of
    Federer 4.2.20, p. 417, for T in I_m(R^n), eps > 0, P, the
    diffeomorphism f and its inverse h. *)
Record integral_approximation_conclusions (m : nat) (eps : R)
    (T P : C m) (f h : X -> X) : Prop := {
  (** Source for [integral_approximation_polyhedral]: P is in P_m(R^n),
      Federer 4.2.20, p. 417. *)
  integral_approximation_polyhedral : integral_polyhedral m P;
  (** Source for [integral_approximation_support]: spt P is contained in
      {x : dist(x, spt T) <= eps}, Federer 4.2.20, p. 417. *)
  integral_approximation_support : spt m P `<=` tube (spt m T) eps;
  (** Source for [integral_approximation_diffeomorphism]: f is a
      diffeomorphism of class 1 mapping R^n onto R^n, with inverse h,
      Federer 4.2.20, p. 417 (3.1.18, p. 229). *)
  integral_approximation_diffeomorphism :
    is_norm_diffeomorphism hNX hNX U U f h 1;
  (** Source for [integral_approximation_normal_mass]: N(P - f# T) <=
      eps, Federer 4.2.20, p. 417, with f# of 4.1.14, p. 371. *)
  integral_approximation_normal_mass :
    forall (hImage : forall x, U x -> U (f x))
      (hLocal : @is_locally_metric_lipschitz R XT XT U f) (hT : flat m T),
    (N m (P - @CurrentFlatLipschitzPushforward.value R h2 n n m U U hU hU
      f hImage hLocal T hT) <= eps%:E)%E;
  (** Source for [integral_approximation_lipschitz]: Lip(f) <= 1 + eps,
      Federer 4.2.20, p. 417. *)
  integral_approximation_lipschitz :
    forall x y, NX (f x - f y) <= (1 + eps) * NX (x - y);
  (** Source for [integral_approximation_inverse_lipschitz]: Lip(f^-1)
      <= 1 + eps, Federer 4.2.20, p. 417. *)
  integral_approximation_inverse_lipschitz :
    forall x y, NX (h x - h y) <= (1 + eps) * NX (x - y);
  (** Source for [integral_approximation_displacement]: |f(x) - x| <= eps
      for x in R^n, Federer 4.2.20, p. 417. *)
  integral_approximation_displacement : forall x, NX (f x - x) <= eps;
  (** Source for [integral_approximation_far]: f(x) = x if
      dist(x, spt T) >= eps, Federer 4.2.20, p. 417. *)
  integral_approximation_far :
    forall x, (forall a, spt m T a -> eps <= NX (x - a)) -> f x = x
}.
End IntegralApproximationConclusions.

Section IntegralApproximationStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Local Notation C hU p := (@current_space R h2 n U hU p).
Local Notation integral hU p T := (@is_integral_current R h2 n U hU p T).

(** Source for [integral_approximation_4_2_20_statement]: the statement
    of Federer 4.2.20, p. 417 (Approximation theorem), for currents of
    degree m in R^n. *)
Definition integral_approximation_4_2_20_statement (m : nat) : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : C hU m) (eps : R),
  integral hU m T -> 0 < eps ->
  exists (P : C hU m) (f h : X -> X),
    integral_approximation_conclusions eps T P f h.
End IntegralApproximationStatement.

Section IntegralApproximationCorollaryStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).

(** Source for [integral_approximation_4_2_21_statement]: the statement
    of Federer 4.2.21, p. 418 (Corollary), for currents of degree m in
    R^n: for T in I_m(R^n), rho > 0 and a compact K with spt T c Int K,
    some P in P_m(R^n) has P - T in script F_(m,K)(R^n),
    F_K(P - T) <= rho and N(P) <= N(T) + rho. *)
Definition integral_approximation_4_2_21_statement (m : nat) : Prop :=
  forall (K : Index) (T : C m) (rho : R),
  integral m T -> 0 < rho ->
  (forall x, spt m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  exists P : C m, [/\ integral_polyhedral m P, IFlat m K (P - T),
    forall hPT : IFlat m K (P - T), Size m K (P - T) hPT <= rho &
    (N m P <= N m T + rho%:E)%E].
End IntegralApproximationCorollaryStatement.
