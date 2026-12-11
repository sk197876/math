(** Federer (1969), 4.2.19, p. 416: the local step of the proof, as a
    proposition.  For R in I_m(R^n), m = j + 1, with dR in P_(m-1)(R^n),
    and 0 < t < 1, Federer obtains for ||R|| almost all b and arbitrarily
    small r > 0 with B(b, r) c R^n ~ spt dR a diffeomorphism f of class 1
    of R^n onto R^n with Lip(f) <= t^-1, Lip(f^-1) <= t^-1, f(x) = x
    whenever |x - b| >= r, and an integral polyhedral chain Psi with
      M(Psi - f#[R restr B(b, r)]) < 2 (t^-m - 1) ||R|| B(b, r),
    and spt Psi c B(b, r).  The formal statement records spt Psi c
    B(b, 2 r), which suffices for the proof (4 r < delta on p. 416), and
    b in spt R, which holds for ||R|| almost all b.  B(b, r) is the closed
    ball {x : |x - b| <= r}; R restr B(b, r) is [ball_restriction] and
    ||R|| B(b, r) is [ball_mass] (4.2.15, p. 411). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  LipschitzUP CurrentDomain CurrentSpaces CurrentBoundary CurrentMassSealed
  FlatCurrentsUP IntegralCurrentClassesUP PolyhedralCurrentUnion
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentFlatLipschitzPushforwardSealed BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityBallMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningLocalData.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation flat k := (@is_flat_current R h2 n k Full hFull).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Variable T : C m.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.

(** Source for [straightening_local_piece]: the objects attached to the
    ball B(b, r) in Federer 4.2.19, p. 416: the diffeomorphism f of
    3.1.23 with inverse f', Lip(f) <= t^-1, Lip(f^-1) <= t^-1,
    f(x) = x whenever |x - b| >= r, and Psi in P_m(R^n) with
    spt Psi c B(b, 2 r) and
    M(Psi - f#[R restr B(b, r)]) < 2 (t^-m - 1) ||R|| B(b, r),
    for every choice of the proof arguments of f#. *)
Definition straightening_local_piece (t : R) (b : X) (r : R)
    (f f' : X -> X) (Psi : C m) : Prop :=
  [/\ is_norm_diffeomorphism hNX hNX Full Full f f' 1,
    (forall x y, NX (f x - f y) <= t^-1 * NX (x - y)) /\
    (forall x y, NX (f' x - f' y) <= t^-1 * NX (x - y)),
    forall x, r <= NX (x - b) -> f x = x,
    is_integral_polyhedral_current Psi /\
      (forall x, spt m Psi x -> NX (x - b) <= 2 * r) &
    forall (hLocal : @is_locally_metric_lipschitz R XT XT Full f)
      (hR : flat m (ball_restriction hT b r)),
    (M m (Psi - @CurrentFlatLipschitzPushforward.value R h2 n n m Full Full
      hFull hFull f hImage hLocal (ball_restriction hT b r) hR) <
      (2 * (t ^- m - 1) * ball_mass hT b r)%:E)%E].

(** Source for [straightening_local_data]: the existence of the objects
    of [straightening_local_piece] for the ball B(b, r), Federer 4.2.19,
    p. 416. *)
Definition straightening_local_data (t : R) (b : X) (r : R) : Prop :=
  exists (f f' : X -> X) (Psi : C m), straightening_local_piece t b r f f' Psi.
End PolyhedralStraighteningLocalData.

Section PolyhedralStraighteningLocalStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).

(** Source for [straightening_local_step_statement]: Federer 4.2.19,
    p. 416, lines 4-23: for R in I_m(R^n), m = j + 1, with dR in
    P_(m-1)(R^n), and 0 < t < 1, ||R|| almost every b lies in spt R and
    has arbitrarily small radii r > 0 with B(b, r) c R^n ~ spt dR
    carrying [straightening_local_data]. *)
Definition straightening_local_step_statement (j : nat) : Prop :=
  forall (T : C j.+1)
    (hT : @is_integration_representable_current R h2 n j.+1 Full hFull T)
    (t : R),
  @is_integral_current R h2 n Full hFull j.+1 T ->
  @is_integral_polyhedral_current R h2 n j Full hFull (bd j T) ->
  0 < t < 1 ->
  exists Z : set XT,
    (@CurrentOpenAmbientVariation.value R h2 n j.+1 Full hFull T hT
      (~` Z) = 0)%E /\
    forall b, Z b -> spt j.+1 T b /\
      forall rho : R, 0 < rho -> exists r : R, 0 < r < rho /\
        (forall x, NX (x - b) <= r -> ~ spt j (bd j T) x) /\
        straightening_local_data hT t b r.
End PolyhedralStraighteningLocalStatement.
