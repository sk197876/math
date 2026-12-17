(** Federer (1969), 4.3.14, pp. 452–454. The operations used
    on fixed currents are the original dilation pushforwards. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentDilation
  CurrentProperSupportMapAgreement SmoothFormPullbackComposition
  CurrentPushforwardCompositionParameters CurrentPushforwardLinear CurrentPushforwardSealed
  CurrentPushforwardMapAgreement CurrentPushforwardDataIndependence CurrentPushforwardBoundary
  CurrentOrientedCone.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeDilationAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation D a := (@current_dilation_map R n a).
Local Notation im a := (@current_dilation_image R n a).
Local Notation hD a := (@current_dilation_smooth R n a).
Local Notation Dil j a ha T := (@current_dilation R h2 n j a ha T).
Local Notation Bd j T := (@current_boundary R h2 n j U hU T).

(** Federer (1969), 4.2.8, p. 405, the dilation map, and
    4.1.7, p. 359, the composition of its proper pushforwards
    used in 4.3.14, p. 454. *)
Lemma current_cone_dilation_multiply j (a b : R) (ha : 0<a) (hb : 0<b) (T : C j) :
  Dil j a ha (Dil j b hb T) = Dil j (a*b) (mulr_gt0 ha hb) T.
Proof.
pose pa := @current_dilation_proper R h2 n j a ha (Dil j b hb T).
pose pb := @current_dilation_proper R h2 n j b hb T.
pose pab := @current_dilation_proper R h2 n j (a*b) (mulr_gt0 ha hb) T.
pose fa := D a.
pose fb := D b.
pose fab := D (a*b).
pose gIm := @current_smooth_composite_image R n n n U U U fb fa (im b) (im a).
pose gSm := @current_smooth_composite_class R n n n U U fb fa (im b) (hD b) (hD a).
have eMap x : U x -> fa (fb x) = fab x by move=> _; rewrite /fa /fb /fab !current_dilation_mapE scalerA.
pose pComp := @current_proper_support_map_agreement R h2 n n j U U hU T
  fab (fun x => fa (fb x)) (im (a*b)) gIm (fun x hx=>esym (eMap x hx)) pab.
have hComp := @current_pushforward_composition_parameters R h2 n n n j U U U hU hU hU
  fb fa (im b) (im a) (hD b) (hD a) T pComp pb pa.
have eComp := @current_pushforward_map_agreement R h2 n n j U U hU hU
  (fun x => fa (fb x)) fab gIm (im (a*b)) gSm (hD (a*b)) T pComp pab eMap.
exact: (etrans (esym hComp) eComp).
Qed.

(** Federer (1969), 4.1.7, pp. 356 and 359, the linearity
    of the dilation pushforward used for the caps of 4.3.14, p. 454. *)
Lemma current_cone_dilation_subtract j (a : R) (ha : 0<a) (T S : C j) :
  Dil j a ha (T-S) = Dil j a ha T - Dil j a ha S.
Proof.
have h := @current_pushforward_linear R h2 n n j U U hU hU (D a) (im a) (hD a)
  (-1) S T (@current_dilation_proper R h2 n j a ha S) (@current_dilation_proper R h2 n j a ha T)
  (@current_dilation_proper R h2 n j a ha ((-1:R) *: S + T)).
change (Dil j a ha ((-1:R) *: S + T) = (-1:R) *: Dil j a ha S + Dil j a ha T) in h.
by rewrite !scaleN1r [(- S+T)]addrC [(- Dil j a ha S + Dil j a ha T)]addrC in h.
Qed.

(** Federer (1969), 4.1.7, p. 359, the boundary commutes with
    any proper pushforward. Thus the boundary cone in 4.3.14,
    p. 454, is fixed by all positive dilations. *)
Lemma current_cone_boundary_oriented j (T : C j.+1) :
  is_oriented_current_cone T -> is_oriented_current_cone (Bd j T).
Proof.
move=> hC a ha.
pose hP := @current_dilation_proper R h2 n j.+1 a ha T.
pose hB := @current_pushforward_boundary_proper R h2 n n j U U hU T (D a) (im a) hP.
have e := @current_pushforward_boundary R h2 n n j U U hU hU T (D a) (im a) (hD a) hP.
pose B := Bd j T.
have eB : Dil j a ha B = @CurrentPushforward.value R h2 n n j U U hU hU B (D a) (im a) (hD a) hB.
  exact: current_pushforward_data_independent.
rewrite eB -e.
change (Bd j (Dil j.+1 a ha T) = B).
by rewrite (hC a ha).
Qed.
End CurrentConeDilationAlgebra.
