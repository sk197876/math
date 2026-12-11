(** Federer (1969), 4.2.9, pp. 406-408: definitions only.  Nothing is
    proved here.

    (a) The conclusions (1)-(7) of the deformation theorem, i.e. all
    conclusions except (8) and (9), as records and statements parallel
    to those of DeformationTheoremStatement.v; they are proved without
    any further hypothesis in DeformationTheorem.v
    ([federer_4_2_9_main]).

    (b) The hypothesis [deformation_polyhedral_chain_hypothesis], under
    which DeformationTheorem.v proves the full statement
    [deformation_theorem_4_2_9_statement] ([federer_4_2_9]).  It is the
    step of the proof of (8) and (9) on p. 407 that is not formalised
    here: if B is a (integral) polyhedral chain of dimension p <= n,
    then for L^n almost all a in A = [-1,1]^n the deformation chain
    sum_(i=p)^n H(sigma_i o tau_a, sigma_(i+1) o tau_a)B (with
    sigma_(n+1) o tau_a replaced by the identity) is a (integral)
    polyhedral chain.  Federer's argument: W''_(n-p-1) x spt B is
    contained in countably many n - 1 dimensional affine subspaces of
    R^n x R^n, so tau_a(spt B) c R^n ~ W''_(n-p-1) for L^n almost all
    a; then tau_a(B) is a finite sum of polyhedral chains with supports
    in sets xi(B) ~ W''_(n-p-1), xi in Xi, which have (integral)
    polyhedral images under sigma_i# and (integral) polyhedral affine
    deformation chains from sigma_i to sigma_(i+1) (4.1.32, 4.2.6).
    With p = m - 1 and B = dT this gives (8), with p = m and B = T it
    gives (9). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentBoundary CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  EuclideanClosedSupportTube CubicalSkeleton CubicalRetractionSymmetry
  EuclideanLebesgueDimensions DeformationTheoremStatement
  DeformationTheoremDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremMain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Variable hU : forall x : X, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation M p T := (@CurrentMass.value R h2 n p U hU T).
Local Notation bd j T := (@current_boundary R h2 n j U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation normal p T := (@is_normal_current R h2 n U hU p T).
Local Notation integral p T := (@is_integral_current R h2 n U hU p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n U hU p T).
Local Notation polyhedral p T := (@is_polyhedral_current R h2 n p U hU T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma := (deformation_theorem_constant R n).

(** Source for [deformation_theorem_main_conclusions]: the conclusions
    (1), (2), (4)-(7) of Federer 4.2.9, p. 406, for T in N_m(R^n) with
    m = j + 1 > 0, eps > 0 and P, Q in N_m(R^n), S in N_(m+1)(R^n);
    the fields are those of [deformation_theorem_conclusions] without
    (8) and (9). *)
Record deformation_theorem_main_conclusions (j : nat) (eps : R)
    (T P Q : C j.+1) (S : C j.+2) : Prop := {
  deformation_theorem_main_normal :
    [/\ normal j.+1 P, normal j.+1 Q & normal j.+2 S];
  deformation_theorem_main_decomposition : T = P + Q + bd j.+1 S;
  deformation_theorem_main_mass : [/\
    (M j.+1 P * ((eps ^+ j.+1)^-1)%:E <=
      (gamma j.+1)%:E * (M j.+1 T * ((eps ^+ j.+1)^-1)%:E +
        M j (bd j T) * ((eps ^+ j)^-1)%:E))%E,
    (M j (bd j P) * ((eps ^+ j)^-1)%:E <=
      (gamma j.+1)%:E * (M j (bd j T) * ((eps ^+ j)^-1)%:E))%E,
    (M j.+1 Q * ((eps ^+ j.+1)^-1)%:E <=
      (gamma j.+1)%:E * (M j (bd j T) * ((eps ^+ j)^-1)%:E))%E &
    (M j.+2 S * ((eps ^+ j.+2)^-1)%:E <=
      (gamma j.+1)%:E * (M j.+1 T * ((eps ^+ j.+1)^-1)%:E))%E];
  deformation_theorem_main_support :
    spt j.+1 P `|` spt j.+2 S `<=` tube (spt j.+1 T) (2 * n%:R * eps) /\
    spt j (bd j P) `|` spt j.+1 Q `<=`
      tube (spt j (bd j T)) (2 * n%:R * eps);
  deformation_theorem_main_skeleton : [/\
    spt j.+1 P `<=` deformation_dilated_skeleton eps j.+1,
    spt j (bd j P) `<=` deformation_dilated_skeleton eps j &
    polyhedral j.+1 P];
  deformation_theorem_main_integral : integral j.+1 T ->
    [/\ integral_polyhedral j.+1 P, integral j.+1 Q & integral j.+2 S];
  deformation_theorem_main_rectifiable_boundary :
    rectifiable j (bd j T) -> integral j.+1 Q
}.

(** Source for [deformation_theorem_main_conclusions_zero]: the
    conclusions (1), (3)-(6) of Federer 4.2.9, p. 406, for T in N_0(R^n),
    eps > 0 and P, Q in N_0(R^n), S in N_1(R^n); the fields are those of
    [deformation_theorem_conclusions_zero] without (9). *)
Record deformation_theorem_main_conclusions_zero (eps : R)
    (T P Q : C 0%N) (S : C 1%N) : Prop := {
  deformation_theorem_main_zero_normal :
    [/\ normal 0%N P, normal 0%N Q & normal 1%N S];
  deformation_theorem_main_zero_decomposition : T = P + Q + bd 0%N S;
  deformation_theorem_main_zero_mass : [/\
    (M 0%N P <= M 0%N T)%E, Q = 0 &
    (M 1%N S * (eps^-1)%:E <= (gamma 0%N)%:E * M 0%N T)%E];
  deformation_theorem_main_zero_support :
    spt 0%N P `|` spt 1%N S `<=` tube (spt 0%N T) (2 * n%:R * eps);
  deformation_theorem_main_zero_skeleton :
    spt 0%N P `<=` deformation_dilated_skeleton eps 0 /\ polyhedral 0%N P;
  deformation_theorem_main_zero_integral : integral 0%N T ->
    [/\ integral_polyhedral 0%N P, integral 0%N Q & integral 1%N S]
}.
End DeformationTheoremMain.

Section DeformationTheoremMainStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [deformation_theorem_4_2_9_main_statement_positive]: the
    conclusions (1), (2), (4)-(7) of the deformation theorem of Federer
    4.2.9, p. 406, for currents of degree m = j + 1. *)
Definition deformation_theorem_4_2_9_main_statement_positive (j : nat) :
    Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : @current_space R h2 n U hU j.+1) (eps : R),
  @is_normal_current R h2 n U hU j.+1 T -> 0 < eps ->
  exists (P Q : @current_space R h2 n U hU j.+1)
    (S : @current_space R h2 n U hU j.+2),
    deformation_theorem_main_conclusions eps T P Q S.

(** Source for [deformation_theorem_4_2_9_main_statement_zero]: the
    conclusions (1), (3)-(6) of the deformation theorem of Federer
    4.2.9, pp. 406 and 408, for currents of degree 0. *)
Definition deformation_theorem_4_2_9_main_statement_zero : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : @current_space R h2 n U hU 0%N) (eps : R),
  @is_normal_current R h2 n U hU 0%N T -> 0 < eps ->
  exists (P Q : @current_space R h2 n U hU 0%N)
    (S : @current_space R h2 n U hU 1%N),
    deformation_theorem_main_conclusions_zero eps T P Q S.

(** Source for [deformation_theorem_4_2_9_main_statement]: the
    conclusions (1)-(7) of the deformation theorem of Federer 4.2.9,
    p. 406, for currents of degree m in R^n. *)
Definition deformation_theorem_4_2_9_main_statement (m : nat) : Prop :=
  match m with
  | 0%N => deformation_theorem_4_2_9_main_statement_zero
  | j.+1 => deformation_theorem_4_2_9_main_statement_positive j
  end.

(** Source for [deformation_polyhedral_chain_hypothesis]: the step of
    the proof of (8) and (9) of Federer 4.2.9, p. 407, that is assumed,
    not proved: "W''_(n-m) x spt dT is contained in the union of a
    countable family of n - 1 dimensional affine subspaces of R^n x R^n
    ... and we can choose a so that tau_a(spt dT) c R^n ~ W''_(n-m).
    Under these conditions tau_a(dT) is expressible as finite sum of
    polyhedral chains, each with support contained in xi(B) ~ W''_(n-m)
    for some xi in Xi, hence with (integral) polyhedral images under the
    maps sigma_i# ..., and with (integral) polyhedral affine deformation
    chains from sigma_i to sigma_(i+1)."  Formal reading (paraphrase):
    for every current B of dimension p <= n there is an L^n null set N
    such that for a in A ~ N the chain
    sum_(i=p)^n H(sigma_i o tau_a, sigma_(i+1) o tau_a)B
    ([deformation_chain p a B], 4.2.2 deformation chains with the weight
    (u_p o tau_a)/n) is a (integral) polyhedral chain whenever B is.
    For B = dT (p = m - 1) this chain is Q, for B = T (p = m) it is S. *)
Definition deformation_polyhedral_chain_hypothesis : Prop :=
  forall p (B : C p), (p <= n)%N ->
  exists N : set X, Leb N = 0 /\
    forall a, ~ N a -> cubical_unit_cube a ->
      (polyhedral p B -> polyhedral (1 + p) (deformation_chain p a B)) /\
      (integral_polyhedral p B ->
        integral_polyhedral (1 + p) (deformation_chain p a B)).
End DeformationTheoremMainStatement.
