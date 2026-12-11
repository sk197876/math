(** Federer (1969), 4.3.17(1), p. 457. An oriented finite
    manifold patch agrees with the full oriented chart on the
    open part defining the patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness ExteriorGrading AlternatingPairing PairingLinear
  CurrentSpaces CurrentSupportGeometry CurrentSupportAgreement
  CurrentTestSupportValueZero CurrentRectifiableSourceUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationExtension SubmanifoldOrientationAmbientAction
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  CurrentCoefficientNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentOrientedPatch.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation V :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation ev := (@current_test_value R h2 n Full hFull m).
Variables (B W : set XT) (T P : C).
Local Notation A := (B `&` W).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation AT := [the topologicalType of set_type (A : set XT)].
Variables (zeta : BT -> V) (eta : AT -> V).
Hypotheses (hB : @is_euclidean_submanifold R n m 1 B)
  (hA : @is_euclidean_submanifold R n m 1 A).
Hypotheses (hZ : @is_submanifold_orienting_field R h2 n m B zeta)
  (hE : @is_submanifold_orienting_field R h2 n m A eta).
Hypotheses (hT : @is_submanifold_orientation_current R h2 n m Full hFull B
  zeta T)
  (hP : @is_submanifold_orientation_current R h2 n m Full hFull A eta P).

(** Source for [current_tangent_oriented_patch_germ]:
    The original ambient integral pairings agree on tests in W, so the two
    currents have the same ordinary germ there. This supports Federer
    4.3.17(1), pp. 457–458. *)
Theorem current_tangent_oriented_patch_germ : open W ->
  (forall (b : BT) (a : AT), set_val b = set_val a -> zeta b = eta a) ->
  spt (T - P) `<=` ~` W.
Proof.
move=> hW hSame.
have [f [hf [hfOff _]]] := @submanifold_orientation_measurable_extension
  R h2 n m B zeta hB hZ.
have [g [hg [hgOff _]]] := @submanifold_orientation_measurable_extension
  R h2 n m A eta hA hE.
have hT' := @submanifold_orientation_current_ambient_action R h2 n m
  Full hFull B zeta f T hB hf hfOff hT.
have hP' := @submanifold_orientation_current_ambient_action R h2 n m
  Full hFull A eta g P hA hg hgOff hP.
have hSameOn x : W x -> f x = g x.
  move=> hx; case: (pselect (B x))=> hBx.
  - pose b := (exist _ x (mem_set hBx) : BT).
    pose a := (exist _ x (mem_set (conj hBx hx)) : AT).
    exact: (eq_trans (hf b) (eq_trans (hSame b a erefl) (esym (hg a)))).
  rewrite (hfOff x hBx) (hgOff x _); first reflexivity.
  exact: (fun hy => hBx hy.1).
have hSub : Full `&` ~` W `<=` ~` W by move=> x hx; exact hx.2.
apply: subset_trans _ hSub.
apply: (@current_support_difference_agreement R h2 n m Full hFull T P W hW).
move=> phi hPhi.
have e : (fun x => pairing (f x) (ev phi x)) =
    (fun x => pairing (g x) (ev phi x)).
  apply: funext=> x.
  case: (pselect (W x))=> hx; first by rewrite (hSameOn x hx).
  have h0 := @current_test_value_outside_support_bound R h2 n m
    Full hFull phi W hPhi x hx.
  by rewrite h0 !(bil0r (@pairing_bilinear R X R^o m)).
have h1 := hT' phi; have h2' := hP' phi.
rewrite e in h1.
exact: EFin_inj (measure_integral_unique h1 h2').
Qed.
End CurrentTangentOrientedPatch.
