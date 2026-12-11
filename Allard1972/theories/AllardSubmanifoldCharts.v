(** Allard (1972), 2.5, printed p. 422; blueprint labels al:2.5 and
    new:charts. A smooth m dimensional submanifold of R^n is a submanifold
    of class infinity in the sense of Federer 3.1.19, p. 231, given by one
    straightening of every finite class ([is_euclidean_smooth_submanifold]).
    A chart (W, Y, phi, psi) is a coordinate system of Federer 3.1.19(4)
    whose maps have every finite class, so that phi o psi = id on Y and
    M intersect W = psi(Y); the letters phi and psi are interchanged
    relative to Allard (blueprint rem:2.5:def). Smooth maps on M have local
    ambient extensions of class infinity (Federer 3.1.22 with k = infinity,
    and E(W, Z) of Federer 4.1.1). This module proves the existence of
    charts with convex parameter domain, the openness of both domains, the
    inverse and homeomorphism laws, the tangent planes and inverse
    differentials, and the characterisation of smooth maps by charts. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  InnerConvex NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormBoundedLinearTopology
  NormDifferentialInverseIdentities TangentConeUP HomeomorphismUP
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP
  SmoothSubmanifoldCoordinates NormCoordinateSystemUP NormCoordinateTopology
  NormCoordinateTangent RelativeClassUP RelativeCoordinateClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Charts.
Variable R : realType.
Variables n m : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation RM d := (real_norm_metric_space (hN d)).

(** Source for [is_submanifold_chart]: blueprint al:2.5, a chart
    (W, Y, phi, psi) of M at a is a coordinate system of Federer 3.1.19(4),
    p. 231, with maps of class infinity: phi on W into Y, psi on Y,
    psi(Y) = M intersect W and phi o psi = id on Y. Convexity of Y is not
    required; the openness of W and Y follows from the class laws. *)
Record is_submanifold_chart (M : set (E n)) (a : E n) (W : set (E n))
    (Y : set (E m)) (phi : E n -> E m) (psi : E m -> E n) : Prop := {
  submanifold_chart_mem : W a;
  submanifold_chart_coordinates :
    forall k, is_norm_coordinate_system (hN n) (hN m) M W Y phi psi k
}.

(** Source for [norm_class_domain_open]: a map of class k has an open
    domain, since class zero requires every point of the domain to be an
    interior point (Federer 3.1.1, p. 209). *)
Lemma norm_class_domain_open p q (A : set (E p)) (f : E p -> E q) k :
  norm_class (hN p) (hN q) A f k -> @open (RM p) A.
Proof.
move=> hf; have h0 := norm_class_continuous hf.
rewrite openE=> x hx.
exact: (proj1 (@norm_domain_interior_neighbourhood R (E p) (N p) (hN p) A x)
  (h0 x hx).1).
Qed.

Section ChartLaws.
Variables (M : set (E n)) (a : E n) (W : set (E n)) (Y : set (E m)).
Variables (phi : E n -> E m) (psi : E m -> E n).
Hypothesis hC : is_submanifold_chart M a W Y phi psi.

(** Source for [submanifold_chart_phi_smooth]: phi is of class infinity
    on W. *)
Lemma submanifold_chart_phi_smooth : norm_class_all_orders (hN n) (hN m) W phi.
Proof.
move=> k.
exact: norm_coordinate_class_forward (submanifold_chart_coordinates hC k).
Qed.

(** Source for [submanifold_chart_psi_smooth]: psi is of class infinity
    on Y. *)
Lemma submanifold_chart_psi_smooth : norm_class_all_orders (hN m) (hN n) Y psi.
Proof.
move=> k.
exact: norm_coordinate_class_backward (submanifold_chart_coordinates hC k).
Qed.

(** Source for [submanifold_chart_open_domain]: W is open. *)
Lemma submanifold_chart_open_domain : @open (RM n) W.
Proof. exact: norm_class_domain_open (submanifold_chart_phi_smooth 0%N). Qed.

(** Source for [submanifold_chart_open_parameters]: Y is open. *)
Lemma submanifold_chart_open_parameters : @open (RM m) Y.
Proof. exact: norm_class_domain_open (submanifold_chart_psi_smooth 0%N). Qed.

(** Source for [submanifold_chart_forward_range]: phi maps W into Y. *)
Lemma submanifold_chart_forward_range x : W x -> Y (phi x).
Proof.
move=> hx.
exact: (norm_coordinate_forward_range
  (submanifold_chart_coordinates hC 0%N) hx).
Qed.

(** Source for [submanifold_chart_backward_range]: psi maps Y into
    M intersect W. *)
Lemma submanifold_chart_backward_range u : Y u -> M (psi u) /\ W (psi u).
Proof.
move=> hu.
exact: (norm_coordinate_backward_membership
  (submanifold_chart_coordinates hC 0%N) hu).
Qed.

(** Source for [submanifold_chart_cancel]: phi o psi = id on Y. *)
Lemma submanifold_chart_cancel u : Y u -> phi (psi u) = u.
Proof.
move=> hu.
exact: (norm_coordinate_cancel (submanifold_chart_coordinates hC 0%N) hu).
Qed.

(** Source for [submanifold_chart_base_inverse]: blueprint new:charts,
    psi o phi is the identity on M intersect W (Federer 3.1.19, p. 231). *)
Theorem submanifold_chart_base_inverse x : M x -> W x -> psi (phi x) = x.
Proof.
move=> hx hw.
exact: (norm_coordinate_base_inverse
  (submanifold_chart_coordinates hC 0%N) hx hw).
Qed.

(** Source for [submanifold_chart_homeomorphism]: blueprint new:charts,
    phi maps M intersect W homeomorphically onto Y with inverse psi
    (Federer 3.1.19, p. 231, coordinate-system paragraph). *)
Theorem submanifold_chart_homeomorphism :
  is_homeomorphism_with_inverse
    (norm_coordinate_forward (hN m) (fun x (hx : (M `&` W) x) => hx.2)
      submanifold_chart_forward_range)
    (norm_coordinate_backward (hN n)
      (norm_coordinate_image (submanifold_chart_coordinates hC 0%N))).
Proof.
have hc := submanifold_chart_coordinates hC 0%N.
exact: (norm_coordinate_homeomorphism (norm_coordinate_class_forward hc)
  (norm_coordinate_class_backward hc) _ _ _ (norm_coordinate_cancel hc)).
Qed.

(** Source for [submanifold_chart_tangent]: blueprint new:charts, for
    x in M intersect W the tangent cone Tan(M, x) is the range of
    D psi(phi(x)), D phi(x) o D psi(phi(x)) = id, and D phi(x) restricted
    to Tan(M, x) is the inverse of D psi(phi(x)) (Federer 3.1.22,
    p. 236, coordinate differentials). *)
Theorem submanifold_chart_tangent x (Dphi : Hom (E n) (E m))
    (Dpsi : Hom (E m) (E n)) :
  M x -> W x ->
  has_norm_differential (N n) (N m) W phi x Dphi ->
  has_norm_differential (N m) (N n) Y psi (phi x) Dpsi ->
  [/\ cancel Dpsi Dphi,
    forall v, norm_tangent_cone (N n) M x v -> Dpsi (Dphi v) = v &
    norm_tangent_cone (N n) M x = range Dpsi].
Proof.
move=> hMx hWx hphi hpsi.
have [h1 [h2 h3]] := norm_coordinate_tangent_inverse
  (submanifold_chart_coordinates hC 1%N) hMx hWx hphi hpsi.
by split.
Qed.

(** Source for [submanifold_chart_differential_left_inverse]: for u in Y,
    D phi(psi(u)) o D psi(u) = id, so D psi(u) is injective. *)
Theorem submanifold_chart_differential_left_inverse u (Dphi : Hom (E n) (E m))
    (Dpsi : Hom (E m) (E n)) :
  Y u ->
  has_norm_differential (N m) (N n) Y psi u Dpsi ->
  has_norm_differential (N n) (N m) W phi (psi u) Dphi ->
  cancel Dpsi Dphi.
Proof.
move=> hu hpsi hphi w.
have hid := @norm_differentials_left_inverse R (E m) (E n) (N m) (N n)
  (hN m) (hN n) Y W psi phi u Dpsi Dphi
  (fun v hv => (submanifold_chart_backward_range hv).2)
  (fun v hv => submanifold_chart_cancel hv) hpsi hphi.
have hw := congr1 (fun L : Hom (E m) (E m) => L w) hid.
by rewrite hom_compE hom_of_linearE /= in hw.
Qed.

End ChartLaws.

(** Source for [submanifold_chart_exists]: blueprint new:charts, first
    assertion: a smooth m dimensional submanifold has at each of its
    points a chart with convex parameter domain. The coordinate system
    comes from the argument of Federer 3.1.19(1) to (4), p. 231, applied
    to a straightening of class infinity. *)
Theorem submanifold_chart_exists (M : set (E n)) a :
  @is_euclidean_smooth_submanifold R n m M -> M a ->
  exists W Y phi psi, is_submanifold_chart M a W Y phi psi /\ is_inner_convex Y.
Proof.
move=> hM ha.
have [W [Y [phi [psi [hW [hY [hphi [hpsi [hWY [hYW [him hc]]]]]]]]]]] :=
  smooth_submanifold_convex_coordinates hM ha.
exists W, Y, phi, psi; split=> //; split.
- exact: (@norm_domain_interior_member R (E n) (N n) (hN n) W a hW).
- move=> k; split.
  + exact: hphi k.
  + exact: hpsi k.
  + exact: hWY.
  + exact: him.
  + exact: hc.
Qed.

Section SmoothMaps.
Variable p : nat.

(** Source for [is_submanifold_smooth_map]: blueprint al:2.5, a map F of
    M into R^p is smooth if each point of M has an ambient neighbourhood W
    and a map G of class infinity on W agreeing with F on M intersect W.
    This is class infinity relative to M (Federer 3.1.22, p. 236), with
    one extension of every finite class. *)
Definition is_submanifold_smooth_map (M : set (E n)) (F : E n -> E p) :=
  forall a, M a -> exists (W : set (E n)) (G : E n -> E p),
    W a /\ norm_class_all_orders (hN n) (hN p) W G /\
    forall x, M x -> W x -> F x = G x.

(** Source for [submanifold_smooth_map_relative_class]: a smooth map is
    of class k relative to M in the sense of Federer 3.1.22, p. 236, for
    every k. *)
Lemma submanifold_smooth_map_relative_class (M : set (E n)) (F : E n -> E p) k :
  is_submanifold_smooth_map M F ->
  @norm_class_relative R (E n) (E p) (N n) (N p) (hN n) (hN p) setT M F k.
Proof.
move=> hF b hb; have [W [G [hWb [hG hFG]]]] := hF b hb.
exists W, G; split=> //; split; first exact: hG k.
by move=> x hx hw; split=> //; exact: hFG x hx hw.
Qed.

(** Source for [submanifold_smooth_map_coordinates]: blueprint
    new:charts, a smooth map composed with the parametrisation psi of any
    chart is of class infinity on Y (Federer 3.1.22, p. 236, final
    paragraph, for every finite class). *)
Theorem submanifold_smooth_map_coordinates (M : set (E n)) (F : E n -> E p)
    a W Y phi psi :
  is_submanifold_smooth_map M F -> is_submanifold_chart M a W Y phi psi ->
  norm_class_all_orders (hN m) (hN p) Y (fun u => F (psi u)).
Proof.
move=> hF hC k.
exact: (relative_class_in_coordinates (submanifold_chart_coordinates hC k)
  (submanifold_smooth_map_relative_class k hF)).
Qed.

(** Source for [submanifold_chart_local_extension]: blueprint new:charts,
    if F o psi is of class infinity on Y, then F o psi o phi is of class
    infinity on W and agrees with F on M intersect W. *)
Theorem submanifold_chart_local_extension (M : set (E n)) (F : E n -> E p)
    a W Y phi psi :
  is_submanifold_chart M a W Y phi psi ->
  norm_class_all_orders (hN m) (hN p) Y (fun u => F (psi u)) ->
  norm_class_all_orders (hN n) (hN p) W (fun x => F (psi (phi x))) /\
  forall x, M x -> W x -> F (psi (phi x)) = F x.
Proof.
move=> hC hF; split.
- move=> k; exact: (norm_class_compose_on
    (@submanifold_chart_forward_range M a W Y phi psi hC)
    (submanifold_chart_phi_smooth hC k) (hF k)).
- by move=> x hx hw; rewrite (submanifold_chart_base_inverse hC hx hw).
Qed.

(** Source for [submanifold_smooth_mapP]: blueprint new:charts, a map F
    on a smooth submanifold is smooth if and only if F o psi is of class
    infinity for every chart (W, Y, phi, psi). *)
Theorem submanifold_smooth_mapP (M : set (E n)) (F : E n -> E p) :
  @is_euclidean_smooth_submanifold R n m M ->
  is_submanifold_smooth_map M F <->
  forall a W Y phi psi, is_submanifold_chart M a W Y phi psi ->
    norm_class_all_orders (hN m) (hN p) Y (fun u => F (psi u)).
Proof.
move=> hM; split=> [hF a W Y phi psi hC|hF a ha].
  exact: submanifold_smooth_map_coordinates hF hC.
have [W [Y [phi [psi [hC _]]]]] := submanifold_chart_exists hM ha.
have [hG hFG] := submanifold_chart_local_extension hC (hF a W Y phi psi hC).
exists W, (fun x => F (psi (phi x))).
split; first exact: submanifold_chart_mem hC.
by split=> // x hx hw; rewrite (hFG x hx hw).
Qed.

End SmoothMaps.
End Charts.
