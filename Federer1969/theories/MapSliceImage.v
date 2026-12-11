(** Federer (1969), 4.3.1, pp. 435–436: the images f#(T restricted psi)
    and the linear function defining T restricted f^# phi.

    Setting of 4.3.1: U is an open subset of R^N, f : U -> R^n is
    locally Lipschitzian, T is a flat chain in F_m(U) with m >= n.  We
    write m = k + n, so k = m - n is the degree of the test forms psi in
    D^(m-n)(U).  For psi in D^k(U) the contraction T restricted psi is a
    flat chain of degree n (4.1.17, p. 374), so f#(T restricted psi) is
    defined by 4.1.14, p. 371, and lies in F_n(R^n).  For a bounded
    Baire n-form phi on R^n the printed definition is

      [T restricted f^# phi](psi) =
        (-1)^(n(m-n)) integral <xi_psi, phi> dL^n,

    with f#(T restricted psi) = L^n wedge xi_psi.  This file defines the
    right side as [map_slice_functional] and proves its linearity in psi
    and T, and the identity f#(T restricted d sigma) =
    f#((boundary T) restricted sigma) of p. 436. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms LipschitzUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentContraction
  CurrentContractionLeftLinear CurrentBoundary CurrentBoundaryContraction
  CurrentDegreeTransport CurrentTestExteriorDerivative
  SmoothCurrentExteriorDerivative CurrentAboveDimension SmoothCompactSet
  FlatCurrentsUP FlatCurrentUnion FlatCurrentBoundary
  FlatCurrentSmoothContraction CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary MapSliceTopAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceImage.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CY d:=(@current_space R h2 n Full hFull d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation Push d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N n d U Full hU hFull f hImage hLocal T hT).
Local Notation A:=(A_m Y R^o n).

(** Source for [map_slice_contraction_flat]: T restricted psi is a
    flat chain whenever T is, Federer 4.3.1, p. 435, through 4.1.17,
    p. 374.  Supporting lemma. *)
Lemma map_slice_contraction_flat (T:C (k+n)) (psi:DT k):
  @is_flat_current R h2 N (k+n) U hU T->
  @is_flat_current R h2 N n U hU (contract psi T).
Proof.
move=>[K hK];exists K.
exact:(@flat_current_smooth_contraction_supported R h2 N k n U hU K
  (inc k psi) T hK).
Qed.

(** Source for [map_slice_image]: f#(T restricted psi) in
    F_n(R^n), Federer 4.3.1, p. 435.  Definition: the Lipschitz image
    of 4.1.14, p. 371, of the flat chain T restricted psi. *)
Definition map_slice_image (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):CY n:=
  Push n (contract psi T) (map_slice_contraction_flat psi hT).

(** Source for [map_slice_image_flat]: f#(T restricted psi) belongs to
    F_n(R^n), Federer 4.3.1, p. 435, by 4.1.14, p. 371.  Supporting
    lemma. *)
Lemma map_slice_image_flat (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  @is_flat_current R h2 n n Full hFull (map_slice_image hT psi).
Proof.
exact:(@CurrentFlatLipschitzPushforward.laws R h2 N n n U Full hU hFull
  f hImage hLocal (contract psi T) (map_slice_contraction_flat psi hT)).1.
Qed.

(** Source for [map_slice_image_proof_independent]: the image does not
    depend on the flatness proof, Federer 4.3.1, p. 435.  Supporting
    lemma. *)
Lemma map_slice_image_proof_independent (T:C (k+n))
    (hT hT':@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  map_slice_image hT psi=map_slice_image hT' psi.
Proof.
exact:(@current_flat_lipschitz_pushforward_proof_independent R h2 N n n
  U Full hU hFull f hImage hLocal).
Qed.

(** Source for [map_slice_image_linear]: psi |-> f#(T restricted psi)
    is linear, Federer 4.3.1, p. 435, so that T restricted f^# phi is
    a linear function on D^(m-n)(U).  Supporting lemma. *)
Lemma map_slice_image_linear (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (c:R) (psi chi:DT k):
  map_slice_image hT (c*:psi+chi)=
    c*:map_slice_image hT psi+map_slice_image hT chi.
Proof.
rewrite /map_slice_image.
have hSum:contract (c*:psi+chi) T=c*:contract psi T+contract chi T.
  rewrite (linearP (inc k)).
  exact:(@current_contraction_left_linear R h2 N k n U hU T c
    (inc k psi) (inc k chi)).
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n U Full
  hU hFull f hImage hLocal _ _ (map_slice_contraction_flat (c*:psi+chi) hT)
  (@flat_current_linear_combination R h2 N n U hU c _ _
    (map_slice_contraction_flat psi hT) (map_slice_contraction_flat chi hT))
  hSum).
exact:(@current_flat_lipschitz_pushforward_linear R h2 N n n U Full hU hFull
  f hImage hLocal c _ _ (map_slice_contraction_flat psi hT)
  (map_slice_contraction_flat chi hT)).
Qed.

(** Source for [map_slice_image_linear_current]: T |-> f#(T restricted
    psi) is linear on F_m(U), Federer 4.3.1, p. 436, used for the
    decomposition T = (T - dS) + dS.  Supporting lemma. *)
Lemma map_slice_image_linear_current (c:R) (T S:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T)
    (hS:@is_flat_current R h2 N (k+n) U hU S)
    (hTS:@is_flat_current R h2 N (k+n) U hU (c*:T+S)) (psi:DT k):
  @map_slice_image (c*:T+S) hTS psi=
    c*:@map_slice_image T hT psi+@map_slice_image S hS psi.
Proof.
rewrite /map_slice_image.
have hSum:contract psi (c*:T+S)=c*:contract psi T+contract psi S.
  by rewrite linearP.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n U Full
  hU hFull f hImage hLocal _ _ (map_slice_contraction_flat psi hTS)
  (@flat_current_linear_combination R h2 N n U hU c _ _
    (map_slice_contraction_flat psi hT) (map_slice_contraction_flat psi hS))
  hSum).
exact:(@current_flat_lipschitz_pushforward_linear R h2 N n n U Full hU hFull
  f hImage hLocal c _ _ (map_slice_contraction_flat psi hT)
  (map_slice_contraction_flat psi hS)).
Qed.

(** Source for [map_slice_functional]: the linear function
    [T restricted f^# phi](psi) = (-1)^(n(m-n)) integral <xi_psi, phi>
    dL^n on D^(m-n)(U), Federer 4.3.1, p. 435, with m - n = k.
    Definition. *)
Definition map_slice_functional (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (psi:DT k):R:=
  (-1)^+(n*k)*map_slice_top_action (map_slice_image hT psi) phi.

(** Source for [map_slice_functional_linear]: the functional is linear
    in psi, Federer 4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_functional_linear (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (c:R)
    (psi chi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  map_slice_functional hT phi (c*:psi+chi)=
    c*map_slice_functional hT phi psi+map_slice_functional hT phi chi.
Proof.
move=>hPhi;rewrite /map_slice_functional map_slice_image_linear.
rewrite (map_slice_top_action_linear c hPhi (map_slice_image_flat hT psi)
  (map_slice_image_flat hT chi)).
by rewrite mulrDr mulrCA.
Qed.

(** Source for [map_slice_functional_linear_current]: the functional is
    linear in T, Federer 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_functional_linear_current (c:R) (T S:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T)
    (hS:@is_flat_current R h2 N (k+n) U hU S)
    (hTS:@is_flat_current R h2 N (k+n) U hU (c*:T+S)) (phi:Y->A) (psi:DT k):
  is_map_slice_bounded_baire_form h2 phi->
  @map_slice_functional (c*:T+S) hTS phi psi=
    c*@map_slice_functional T hT phi psi+@map_slice_functional S hS phi psi.
Proof.
move=>hPhi;rewrite /map_slice_functional
  (map_slice_image_linear_current hT hS hTS).
rewrite (map_slice_top_action_linear c hPhi (map_slice_image_flat hT psi)
  (map_slice_image_flat hS psi)).
by rewrite mulrDr mulrCA.
Qed.
End MapSliceImage.

Section MapSliceImageBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n j:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CY d:=(@current_space R h2 n Full hFull d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation Push d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N n d U Full hU hFull f hImage hLocal T hT).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation Tr:=(fun d q (h:d=q)=>
  @current_degree_transport R h2 N U hU d q h).
Local Notation A:=(A_m Y R^o n).

(** Source for [map_slice_flat_degree_transport]: identifying equal
    degrees preserves flatness, supporting Federer 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_flat_degree_transport d q (h:d=q) (T:C d):
  flat d T->flat q (Tr d q h T).
Proof. by case:q /h. Qed.

(** Source for [map_slice_degree_transport_id]: identifying a degree
    with itself is the identity, supporting Federer 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_degree_transport_id d (h:d=d) (T:C d):Tr d d h T=T.
Proof. by rewrite (eq_irrelevance h erefl). Qed.

Variable T:C (j.+1+n).
Hypothesis hT:flat (j.+1+n) T.

(** Source for [map_slice_boundary_flat]: dT is a flat chain whenever
    T is, Federer 4.3.1, p. 436, through 4.1.12, p. 368.  Supporting
    lemma. *)
Lemma map_slice_boundary_flat:flat (j+n) (bd (j+n) T).
Proof.
case:hT=>K hK;exists K.
exact:(@flat_current_boundary_supported R h2 N (j+n) U hU K T hK).
Qed.

(** Source for [map_slice_image_boundary]: "If m > n and sigma in
    D^(m-n-1)(U), then f#(T restricted d sigma) =
    f#[(dT) restricted sigma], because f#(T restricted sigma) in
    D_(n+1)(R^n) = {0}", Federer 4.3.1, p. 436.  Direct
    formalisation with m - n - 1 = j. *)
Theorem map_slice_image_boundary (sigma:DT j):
  @map_slice_image R h2 N n j.+1 U hU f hLocal T hT
    (@current_test_exterior_derivative R h2 N j U hU sigma)=
  @map_slice_image R h2 N n j U hU f hLocal (bd (j+n) T)
    map_slice_boundary_flat sigma.
Proof.
rewrite /map_slice_image.
pose T':=Tr _ _ (esym (addnS j n)) T.
have hT':flat (j+n.+1) T'.
  exact:map_slice_flat_degree_transport.
pose Z:=@current_contraction R h2 N j n.+1 U hU (inc j sigma) T'.
have hZ:flat n.+1 Z.
  case:hT'=>K hK;exists K.
  exact:(@flat_current_smooth_contraction_supported R h2 N j n.+1 U hU K
    (inc j sigma) T' hK).
have hBZ:flat n (bd n Z).
  case:hZ=>K hK;exists K.
  exact:(@flat_current_boundary_supported R h2 N n U hU K Z hK).
have hFormula:=@current_boundary_contraction R h2 N j n U hU T (inc j sigma).
rewrite -(@current_test_exterior_derivative_inclusion R h2 N j U hU sigma)
  in hFormula.
rewrite map_slice_degree_transport_id -/T' -/Z in hFormula.
set Y0:=@current_contraction R h2 N j.+1 n U hU _ T in hFormula *.
have hY0:flat n Y0:=map_slice_contraction_flat _ hT.
rewrite [Y0 + _]addrC in hFormula.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n U Full
  hU hFull f hImage hLocal _ _ _
  (@flat_current_linear_combination R h2 N n U hU _ _ _ hBZ hY0) hFormula).
rewrite (@current_flat_lipschitz_pushforward_linear R h2 N n n U Full hU hFull
  f hImage hLocal _ _ _ hBZ hY0).
rewrite -(@current_flat_lipschitz_pushforward_boundary R h2 N n n U Full
  hU hFull f hImage hLocal Z hZ hBZ).
rewrite (@current_above_dimension R h2 n n.+1 (ltnSn n) Full hFull
  (Push n.+1 Z hZ)).
rewrite linear0 scaler0 add0r.
exact:(@current_flat_lipschitz_pushforward_proof_independent R h2 N n n
  U Full hU hFull f hImage hLocal).
Qed.

(** Source for [map_slice_functional_boundary]: [T restricted f^#
    phi](d sigma) = (-1)^n [(dT) restricted f^# phi](sigma), Federer
    4.3.1, p. 436, the functional form of "d(T restricted f^# phi) =
    (-1)^n (dT) restricted f^# phi".  Direct formalisation. *)
Theorem map_slice_functional_boundary (phi:Y->A) (sigma:DT j):
  @map_slice_functional R h2 N n j.+1 U hU f hLocal T hT phi
    (@current_test_exterior_derivative R h2 N j U hU sigma)=
  (-1)^+n*@map_slice_functional R h2 N n j U hU f hLocal (bd (j+n) T)
    map_slice_boundary_flat phi sigma.
Proof.
rewrite /map_slice_functional map_slice_image_boundary.
by rewrite mulrA -exprD mulnS.
Qed.
End MapSliceImageBoundary.
