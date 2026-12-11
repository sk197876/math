(** Federer (1969), 4.2.19, p. 415: the statement of the lemma, as a
    proposition.  Nothing is proved here; the file fixes the exact form of
    the statement, which is proved as [federer_4_2_19_of_deformation] under
    the statement of 4.2.9.
    Printed statement.  If R is in I_m(R^n), delta > 0 and either m = 0 or
    dR is in P_(m-1)(R^n), then there exist S in I_(m+1)(R^n) and a
    diffeomorphism g of class 1 mapping R^n onto R^n such that
      g# R - dS is in P_m(R^n),  N(S) < delta,
      spt S c {x : dist(x, spt R) <= delta},
      Lip(g) <= 1 + delta,  Lip(g^-1) <= 1 + delta,
      |g(x) - x| <= delta for x in R^n,
      g(x) = x whenever x is in spt dR or dist(x, spt R) >= delta.
    Formal reading.  The currents are those of the whole space R^n (the
    open set U = R^n, with every proof of its openness, as in the
    statement of 4.2.9 in DeformationTheoremStatement.v).  P_m is the group
    of integral polyhedral chains of 4.1.22
    ([is_integral_polyhedral_current]) and N(S) = M(S) + M(dS) (4.1.7,
    p. 358).  The diffeomorphism is [is_norm_diffeomorphism] of 3.1.18,
    p. 229, of class 1 from R^n onto R^n, with inverse h = g^-1; Lip(f) <= L
    is read as |f(x) - f(y)| <= L |x - y| for all x, y.  The image g# R is
    the flat Lipschitz image of 4.1.14, p. 371
    ([CurrentFlatLipschitzPushforward.value]), for every choice of its
    proof arguments.  The set {x : dist(x, A) <= r} is
    [euclidean_closed_support_tube A r] (as in 4.2.9(4)), and
    dist(x, spt R) >= delta means |x - a| >= delta for every a in spt R
    (dist(x, 0) = oo).  Since d is defined only in positive degree, the
    statement is split: degree m = j + 1 assumes dR in P_j(R^n) and
    concludes g(x) = x on spt dR; degree 0 has neither clause. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP CurrentSpaces
  CurrentBoundary CurrentMassSealed FlatCurrentsUP IntegralCurrentClassesUP
  PolyhedralCurrentUnion EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningConclusions.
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
Local Notation M p T := (@CurrentMass.value R h2 n p U hU T).
Local Notation bd j T := (@current_boundary R h2 n j U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation flat p T := (@is_flat_current R h2 n p U hU T).
Local Notation integral p T := (@is_integral_current R h2 n U hU p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [polyhedral_straightening_conclusions]: the conclusions of
    Federer 4.2.19, p. 415, common to all degrees, for R = T in I_m(R^n),
    delta > 0, S in I_(m+1)(R^n), the diffeomorphism g and its inverse h. *)
Record polyhedral_straightening_conclusions (m : nat) (delta : R)
    (T : C m) (S : C m.+1) (g h : X -> X) : Prop := {
  (** Source for [polyhedral_straightening_integral]: S is in
      I_(m+1)(R^n), Federer 4.2.19, p. 415. *)
  polyhedral_straightening_integral : integral m.+1 S;
  (** Source for [polyhedral_straightening_diffeomorphism]: g is a
      diffeomorphism of class 1 mapping R^n onto R^n, with inverse h,
      Federer 4.2.19, p. 415 (3.1.18, p. 229). *)
  polyhedral_straightening_diffeomorphism :
    is_norm_diffeomorphism hNX hNX U U g h 1;
  (** Source for [polyhedral_straightening_polyhedral]: g# R - dS is in
      P_m(R^n), Federer 4.2.19, p. 415, with g# of 4.1.14, p. 371. *)
  polyhedral_straightening_polyhedral :
    forall (hImage : forall x, U x -> U (g x))
      (hLocal : @is_locally_metric_lipschitz R XT XT U g) (hT : flat m T),
    integral_polyhedral m
      (@CurrentFlatLipschitzPushforward.value R h2 n n m U U hU hU g
        hImage hLocal T hT - bd m S);
  (** Source for [polyhedral_straightening_normal_mass]: N(S) =
      M(S) + M(dS) < delta, Federer 4.2.19, p. 415 (4.1.7, p. 358). *)
  polyhedral_straightening_normal_mass :
    (M m.+1 S + M m (bd m S) < delta%:E)%E;
  (** Source for [polyhedral_straightening_support]: spt S is contained
      in {x : dist(x, spt R) <= delta}, Federer 4.2.19, p. 415. *)
  polyhedral_straightening_support : spt m.+1 S `<=` tube (spt m T) delta;
  (** Source for [polyhedral_straightening_lipschitz]: Lip(g) <=
      1 + delta, Federer 4.2.19, p. 415. *)
  polyhedral_straightening_lipschitz :
    forall x y, NX (g x - g y) <= (1 + delta) * NX (x - y);
  (** Source for [polyhedral_straightening_inverse_lipschitz]:
      Lip(g^-1) <= 1 + delta, Federer 4.2.19, p. 415. *)
  polyhedral_straightening_inverse_lipschitz :
    forall x y, NX (h x - h y) <= (1 + delta) * NX (x - y);
  (** Source for [polyhedral_straightening_displacement]: |g(x) - x| <=
      delta for x in R^n, Federer 4.2.19, p. 415. *)
  polyhedral_straightening_displacement : forall x, NX (g x - x) <= delta;
  (** Source for [polyhedral_straightening_far]: g(x) = x whenever
      dist(x, spt R) >= delta, Federer 4.2.19, p. 415. *)
  polyhedral_straightening_far :
    forall x, (forall a, spt m T a -> delta <= NX (x - a)) -> g x = x
}.
End PolyhedralStraighteningConclusions.

Section PolyhedralStraighteningStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Local Notation C hU p := (@current_space R h2 n U hU p).
Local Notation bd hU j T := (@current_boundary R h2 n j U hU T).
Local Notation spt hU p T := (@current_support R h2 n U hU p T).
Local Notation integral hU p T := (@is_integral_current R h2 n U hU p T).
Local Notation integral_polyhedral hU p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).

(** Source for [polyhedral_straightening_4_2_19_statement_zero]: Federer
    4.2.19, p. 415, for R in I_0(R^n) and delta > 0. *)
Definition polyhedral_straightening_4_2_19_statement_zero : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : C hU 0%N) (delta : R),
  integral hU 0%N T -> 0 < delta ->
  exists (S : C hU 1%N) (g h : X -> X),
    polyhedral_straightening_conclusions delta T S g h.

(** Source for [polyhedral_straightening_4_2_19_statement_positive]:
    Federer 4.2.19, p. 415, for R in I_m(R^n) with m = j + 1 > 0,
    dR in P_(m-1)(R^n) and delta > 0, including g(x) = x on spt dR. *)
Definition polyhedral_straightening_4_2_19_statement_positive (j : nat) :
    Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : C hU j.+1) (delta : R),
  integral hU j.+1 T -> integral_polyhedral hU j (bd hU j T) -> 0 < delta ->
  exists (S : C hU j.+2) (g h : X -> X),
    polyhedral_straightening_conclusions delta T S g h /\
    forall x, spt hU j (bd hU j T) x -> g x = x.

(** Source for [polyhedral_straightening_4_2_19_statement]: the statement
    of Federer 4.2.19, p. 415, for currents of degree m in R^n. *)
Definition polyhedral_straightening_4_2_19_statement (m : nat) : Prop :=
  match m with
  | 0%N => polyhedral_straightening_4_2_19_statement_zero
  | j.+1 => polyhedral_straightening_4_2_19_statement_positive j
  end.
End PolyhedralStraighteningStatement.
