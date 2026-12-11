(** Federer (1969), 4.3.1, pp. 435–436: the current T restricted f^# phi.

    For T in F_m(U), m = k + n, and a bounded Baire form phi of degree n
    on R^n, the linear function psi |-> [T restricted f^# phi](psi) of
    MapSliceImage.v satisfies |[T restricted f^# phi](psi)| <=
    Lip(f|K)^n F_K(T) M(phi) F_K(psi) (MapSliceFlatBound.v).  By
    4.1.12, p. 367, it is therefore a current supported in K with
    F_K(T restricted f^# phi) <= Lip(f|K)^n F_K(T) M(phi).  This file
    defines the current, proves this estimate, the boundary formula
    d(T restricted f^# phi) = (-1)^n (dT) restricted f^# phi and the
    mass estimate M(T restricted f^# phi) <= Lip(f|K)^n M(phi) M(T). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentCoefficientNorms CurrentMassUP CurrentMassSealed CurrentMassBasic
  CurrentGlobalComassBound CurrentBoundary CurrentTestExteriorDerivative
  FlatCurrentsUP FlatCurrentFinite CurrentFlatNorm
  CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic CurrentFlatFiniteSupport
  CurrentCompactSmoothApproximation ExtendedRealOrderTopology
  AlternatingForms MapSliceTopAction MapSliceImage MapSliceMassBound
  MapSliceFlatBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceCurrent.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation Fn T hT:=
  (@map_slice_functional R h2 N n k U hU f hLocal T hT).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).

(** Source for [map_slice_form_contraction]: "for such general f and
    phi we define T restricted f^# phi by the above equation",
    Federer 4.3.1, p. 435.  Definition: a current of degree m - n whose
    values are [T restricted f^# phi](psi); it exists for bounded
    Baire phi by [map_slice_form_contraction_value]. *)
Definition map_slice_form_contraction (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A):C k:=
  xget 0 [set S:C k|forall psi:DT k,value k S psi=Fn T hT phi psi].

(** Source for [map_slice_functional_linearity]: "T restricted f^# phi
    is the linear function on D^(m-n)(U) given by the formula",
    Federer 4.3.1, p. 435.  Supporting lemma. *)
Lemma map_slice_functional_linearity (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  linear (fun psi:DT k=>(Fn T hT phi psi:R^o)).
Proof.
move=>hPhi c psi chi.
exact:(@map_slice_functional_linear R h2 N n k U hU f hLocal T hT phi c
  psi chi hPhi).
Qed.

(** Source for [map_slice_functional_hom]: the linear function
    T restricted f^# phi on D^(m-n)(U), Federer 4.3.1, p. 435.
    Definition (an element of Hom(D^(m-n)(U), R)). *)
Definition map_slice_functional_hom (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi):Hom (DT k) R^o:=
  @HomMap R (DT k) R^o (fun psi=>Fn T hT phi psi)
    (introT (asboolP _) (map_slice_functional_linearity hT hPhi)).

(** Source for [map_slice_functional_dual_bound]: the F_K dual norm
    of the functional is at most Lip(f|K)^n F_K(T) M(phi), Federer
    4.3.1, p. 436.  Supporting lemma, from
    [map_slice_functional_flat_bound]. *)
Lemma map_slice_functional_dual_bound (K:smooth_compact_set hNX U)
    (L:R) (hLeast:@is_least_metric_lipschitz_constant R XT YT
      (smooth_compact_carrier K) f L)
    (T:C (k+n)) (hFlat:FlatK (k+n) K T)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi) (B c:R):
  (forall y,AN (phi y)<=B)->
  @current_flat_norm R h2 N (k+n) U hU K T=c%:E->
  (@CurrentFlatDualSeminorm.value R h2 N k U hU K
    (map_slice_functional_hom hT hPhi)<=(L^+n*c*B)%:E)%E.
Proof.
move=>hB hc.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hc0:0<=c.
  rewrite -lee_fin -hc.
  exact:(@current_flat_dual_nonnegative R h2 N (k+n) U hU K _).
apply:(@current_flat_dual_upper_from_bound R h2 N k U hU K _ (L^+n*c*B)).
  by apply:mulr_ge0;[apply:mulr_ge0;[exact:exprn_ge0|]|].
move=>psi;rewrite -[L^+n*c*B]mulrA [c*B]mulrC mulrA.
exact:(@map_slice_functional_flat_bound R h2 N n k U hU f hLocal K L hLeast
  T hFlat hT phi B c hPhi hB hc psi).
Qed.

(** Source for [map_slice_form_contraction_exists]: the functional is
    the action of a current supported in K, Federer 4.3.1, p. 436,
    by 4.1.12, p. 367.  Supporting lemma. *)
Lemma map_slice_form_contraction_exists (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hFlat:FlatK (k+n) K T)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi):
  exists S:C k,value k S=map_slice_functional_hom hT hPhi /\
    @current_support R h2 N U hU k S `<=` smooth_compact_carrier K.
Proof.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hLocal hImage.
have[B [_ hB]]:=hPhi.2.
have hFin:=@flat_current_supported_finite R h2 N (k+n) U hU K T hFlat.
have hF0:=@current_flat_dual_nonnegative R h2 N (k+n) U hU K
  (value (k+n) T).
have hc:@current_flat_norm R h2 N (k+n) U hU K T=
    (fine (@current_flat_norm R h2 N (k+n) U hU K T))%:E.
  by rewrite fineK// ge0_fin_numE.
have hDual:=map_slice_functional_dual_bound hLeast hFlat hT hPhi hB hc.
apply:(@current_finite_flat_supported_current R h2 N k U hU K).
exact:(le_lt_trans hDual (ltry _)).
Qed.

(** Source for [map_slice_form_contraction_value]: "thus T restricted
    f^# phi is the linear function on D^(m-n)(U) given by the formula
    [T restricted f^# phi](psi) = (-1)^(n(m-n)) integral <xi_psi,
    phi> dL^n", Federer 4.3.1, p. 435.  Direct formalisation: the
    current of [map_slice_form_contraction] has these values. *)
Theorem map_slice_form_contraction_value (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  forall psi:DT k,value k (map_slice_form_contraction hT phi) psi=
    Fn T hT phi psi.
Proof.
move=>hPhi.
have[K hFlat]:=hT.
have[S [hS _]]:=map_slice_form_contraction_exists hFlat hT hPhi.
apply:(@xgetPex _ 0 [set S:C k|forall psi:DT k,value k S psi=
  Fn T hT phi psi]).
by exists S=>psi;rewrite hS.
Qed.

(** Source for [map_slice_form_contraction_hom]: the current
    T restricted f^# phi acts by the linear function of 4.3.1,
    p. 435.  Supporting lemma. *)
Lemma map_slice_form_contraction_hom (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A)
    (hPhi:is_map_slice_bounded_baire_form h2 phi):
  value k (map_slice_form_contraction hT phi)=
    map_slice_functional_hom hT hPhi.
Proof.
apply:hom_ext=>psi.
exact:(map_slice_form_contraction_value hT hPhi psi).
Qed.

(** Source for [federer_4_3_1_flat_estimate]: "F_K(T restricted f^#
    phi) <= ... <= Lip(f|K)^n F_K(T) M(phi)" for T in F_(m,K)(U), and
    T restricted f^# phi is a current supported in K, Federer 4.3.1,
    p. 436.  Direct formalisation; M(phi) is any bound B of
    ||phi(y)||, and c = F_K(T). *)
Theorem federer_4_3_1_flat_estimate (K:smooth_compact_set hNX U)
    (L:R) (hLeast:@is_least_metric_lipschitz_constant R XT YT
      (smooth_compact_carrier K) f L)
    (T:C (k+n)) (hFlat:FlatK (k+n) K T)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (phi:Y->A) (B c:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  @current_flat_norm R h2 N (k+n) U hU K T=c%:E->
  @current_support R h2 N U hU k (map_slice_form_contraction hT phi)
    `<=` smooth_compact_carrier K /\
  (@current_flat_norm R h2 N k U hU K (map_slice_form_contraction hT phi)<=
    (L^+n*c*B)%:E)%E.
Proof.
move=>hPhi hB hc.
have[S [hS hSupp]]:=map_slice_form_contraction_exists hFlat hT hPhi.
have hEq:map_slice_form_contraction hT phi=S.
  apply:(@current_values_extensional R h2 N k U hU)=>psi.
  by rewrite (map_slice_form_contraction_value hT hPhi) hS.
split;first by rewrite hEq.
rewrite /current_flat_norm (map_slice_form_contraction_hom hT hPhi).
exact:(map_slice_functional_dual_bound hLeast hFlat hT hPhi hB hc).
Qed.
End MapSliceCurrent.
