(** Federer (1969), 4.3.1, p. 436: the boundary and mass of
    T restricted f^# phi.

    "If m > n and sigma in D^(m-n-1)(U), then f#(T restricted d sigma)
    = f#[(dT) restricted sigma] ...; consequently
    d(T restricted f^# phi) = (-1)^n (dT) restricted f^# phi."
    "If M(T) < infinity ... T restricted f^# phi in D_(m-n)(U) with
    M(T restricted f^# phi) < infinity."  The mass bound proved here is
    M(T restricted f^# phi) <= Lip(f|K)^n M(phi) M(T). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP SmoothTestSpaces
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentCoefficientNorms CurrentMassUP CurrentMassSealed CurrentMassBasic
  ExtendedSupremumUP CurrentGlobalComassSealed CurrentGlobalComassBound
  CurrentBoundary
  CurrentTestExteriorDerivative FlatCurrentsUP ExtendedRealOrderTopology
  AlternatingForms MapSliceTopAction MapSliceImage MapSliceMassBound
  MapSliceFlatBound MapSliceCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceCurrentBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n j:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation contraction k T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).

(** Source for [federer_4_3_1_boundary]: "If m > n ... consequently
    d(T restricted f^# phi) = (-1)^n (dT) restricted f^# phi",
    Federer 4.3.1, p. 436.  Direct formalisation with m = j + 1 + n,
    for T in F_m(U) and a bounded Baire form phi. *)
Theorem federer_4_3_1_boundary (T:C (j.+1+n)) (hT:flat (j.+1+n) T)
    (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  @current_boundary R h2 N j U hU (contraction j.+1 T hT phi)=
    (-1)^+n*:contraction j (bd (j+n) T)
      (@map_slice_boundary_flat R h2 N n j U hU T hT) phi.
Proof.
move=>hPhi.
apply:(@current_values_extensional R h2 N j U hU)=>sigma.
rewrite current_boundary_evaluation current_value_scale.
rewrite (@map_slice_form_contraction_value R h2 N n j.+1 U hU f hLocal T hT
  phi hPhi).
rewrite (@map_slice_form_contraction_value R h2 N n j U hU f hLocal _ _
  phi hPhi).
exact:(@map_slice_functional_boundary R h2 N n j U hU f hLocal T hT phi
  sigma).
Qed.
End MapSliceCurrentBoundary.

Section MapSliceCurrentMass.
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
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation ZK:=(A_m X R^o k).
Local Notation ZN:=(@current_form_comass R h2 N k).
Local Notation hZN:=(@current_form_comass_real_norm R h2 N k).
Local Notation E:=(@current_smooth_space R h2 N U hU k).
Local Notation ev:=(@current_smooth_value R h2 N U hU k).
Local Notation hE:=(@current_smooth_space_laws R h2 N U hU k).
Local Notation Dk:=(@current_smooth_derivatives R h2 N U hU k).
Local Notation hD:=(@current_smooth_derivative_laws R h2 N U hU k).
Local Notation nu:=(smooth_function_derivative_seminorm hD).
Local Notation inc:=(smooth_test_inclusion hE).

(** Source for [map_slice_unit_test_seminorm]: if M(psi) <= 1 then
    sup {||psi(x)|| : x in K} <= 1, Federer 4.1.7, p. 358, as used for
    M(T restricted f^# phi) in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_unit_test_seminorm (K:smooth_compact_set hNX U)
    (psi:DT k):
  (@CurrentGlobalComass.value R h2 N k U
    (@current_test_value R h2 N U hU k psi)<=1)%E->
  nu K 0%N (inc psi)<=1.
Proof.
move=>hPsi.
have hPoint:=(@current_global_comass_bound R h2 N k U
  (@current_test_value R h2 N U hU k psi) 1).1 hPsi.
apply:(smooth_derivative_seminorm_least
  (smooth_function_derivative_seminorm_laws hD K 0%N))=>// i.
rewrite leqn0=>/eqP->x hx.
have hxU:=smooth_compact_in_domain K x hx.
rewrite (@smooth_derivative_zero_norm R X ZK NX ZN hNX hZN U E ev Dk hD
  (inc psi) x hxU).
exact:hPoint x hxU.
Qed.

(** Source for [federer_4_3_1_mass_estimate]: "If M(T) < infinity ...
    hence T restricted f^# phi in D_(m-n)(U) with M(T restricted f^#
    phi) < infinity", Federer 4.3.1, p. 436.  Direct formalisation of
    the bound M(T restricted f^# phi) <= Lip(f|K)^n M(phi) M(T), which
    is the total mass of "||T restricted f^# phi|| <= Lip(f|K)^n ||T||
    restricted (||phi|| o f)" for bounded phi. *)
Theorem federer_4_3_1_mass_estimate (K:smooth_compact_set hNX U) (L:R)
    (hLeast:@is_least_metric_lipschitz_constant R XT YT
      (smooth_compact_carrier K) f L)
    (T:C (k+n))
    (hFlat:@is_flat_current_supported_in R h2 N (k+n) U hU K T)
    (hT:@is_flat_current R h2 N (k+n) U hU T) (massT:R)
    (hMass:@CurrentMass.value R h2 N (k+n) U hU T=massT%:E)
    (phi:Y->A) (B:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  (@CurrentMass.value R h2 N k U hU
    (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi)<=
    (L^+n*B*massT)%:E)%E.
Proof.
move=>hPhi hB.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have hM0:0<=massT.
  rewrite -lee_fin -hMass.
  exact:(@current_mass_nonnegative R h2 N (k+n) U hU T).
apply:(extended_supremum_least (@CurrentMass.laws R h2 N k U hU _))=>z.
move=>[psi [hPsi <-]].
rewrite lee_fin (@map_slice_form_contraction_value R h2 N n k U hU f hLocal
  T hT phi hPhi psi).
apply:(le_trans (ler_norm _)).
apply:(le_trans (@map_slice_functional_mass_value_bound R h2 N n k U hU f
  hLocal K L hLeast T hFlat massT hMass hT phi B psi hPhi hB)).
have hLB:0<=L^+n*B by apply:mulr_ge0;[exact:exprn_ge0|].
apply:ler_wpM2r=>//.
rewrite -[X in _<=X]mulr1.
apply:ler_wpM2l=>//.
exact:(map_slice_unit_test_seminorm K hPsi).
Qed.
End MapSliceCurrentMass.
