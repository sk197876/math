(** Federer (1969), 4.3.11, p. 449: move the actual
    weighted current into a compact chart. Its unweighted
    normal source is localized by a smooth plateau.
    Apply 4.1.7, pp. 355–358, and 4.1.14–15,
    pp. 370–373. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormOpenDomainLaws HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm AlternatingForms AlternatingZero CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry
  CurrentContraction CurrentScalarPlateau SmoothTestSpaces CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation SmoothCompactSet NormalCurrentsUP IntegralCurrentUnionInclusions
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  LipschitzUP SliceTransverseChartCurrent SliceTransverseWeight SliceTransverseWeightImage
  SliceTransverseWeightAlgebra SliceTransverseWeightLocality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightInChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation st a q := (@current_test_support R h2 a q (U a) (hU a)).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation cv a q := (@current_value R h2 a (U a) (hU a) q).
Local Notation spt a q := (@current_support R h2 a (U a) (hU a) q).
Local Notation Flat a q := (@is_flat_current R h2 a q (U a) (hU a)).
Local Notation Rep a q := (@is_integration_representable_current R h2 a q (U a) (hU a)).
Local Notation Norm a q := (@is_normal_current R h2 a (U a) (hU a) q).
Local Notation Fwd a b f hf q := (@CurrentFlatLipschitzPushforward.value R h2 a b q (U a) (U b)
  (hU a) (hU b) f (fun _ _=>Logic.I) hf).
Local Notation hFwd a b f hf q T hT := (@CurrentFlatLipschitzPushforward.laws R h2 a b q
  (U a) (U b) (hU a) (hU b) f (fun _ _=>Logic.I) hf T hT).1.
Local Notation Weigh a q T hT alpha ha := (@slice_transverse_weight R h2 a q (U a) (hU a) T hT alpha ha).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 N (U N) (hU N) 0%N)).
Variables (Phi : E N->E m) (Psi : E m->E N).
Hypotheses (hPhi : @is_locally_metric_lipschitz R (XT N) (XT m) (U N) Phi)
  (hPsi : @is_locally_metric_lipschitz R (XT m) (XT N) (U m) Psi)
  (hClass : norm_class_one (NX m) (NX N) (U m) Psi).
Variables (T : C N m) (hT : Rep N m T) (gamma : Dt N 0%N).
Hypothesis hNormal : Norm N m T.
Local Notation S := (@current_contraction R h2 N 0 m (U N) (hU N) (inc gamma) T).
Local Notation W0 := (spt N m T `&` st N 0%N gamma).
Hypothesis hInverse : forall x,W0 x -> Psi (Phi x)=x.
Variable O : set (XT N).
Hypotheses (hO : open O) (hOInt : forall x,O x -> norm_domain_interior (NX N) O x)
  (hOne : forall x,O x -> tv N 0%N gamma x=@zero_form R (E N) R^o 1).
Variables (alpha : E N->R) (beta : E m->R).
Hypotheses (hAlpha : norm_class_zero (NX N) NC (U N) alpha)
  (hBeta : norm_class_zero (NX m) NC (U m) beta)
  (hOff : forall x,~O x -> alpha x=0)
  (hComp : norm_class_zero (NX m) NC (U m) (fun x=>alpha (Psi x)))
  (hCoeffs : forall x,(Phi @` W0) x -> beta x=alpha (Psi x)).
Local Notation Q hS := (Fwd N m Phi hPhi m S hS).

(** Source for [slice_transverse_weight_in_chart]: the weighted
    chart piece in the proof of Federer 4.3.11, p. 449, is the
    actual scalar contraction of the original current. *)
Theorem slice_transverse_weight_in_chart :
  exists (hS : Flat N m S) (hQ : Rep m m (Q hS))
      (hR : Flat m m (Weigh m m (Q hS) hQ beta hBeta)),
    Norm N m S /\ Norm m m (Q hS) /\ spt N m S `<=` W0 /\
    spt m m (Q hS) `<=` Phi @` W0 /\
    Fwd m N Psi hPsi m (Q hS) (hFwd N m Phi hPhi m S hS)=S /\
    Fwd m N Psi hPsi m (Weigh m m (Q hS) hQ beta hBeta) hR=Weigh N m T hT alpha hAlpha.
Proof.
have [hS [hSN hQN hSS hQS eS]] :=
  @slice_transverse_compact_chart_current R h2 N m Phi Psi hPhi hPsi T gamma hNormal hInverse.
pose Q0 := Q hS.
have [hQF hQM] := @normal_current_is_flat_finite_mass R h2 m m (U m) (hU m) Q0 hQN.
pose hQ := @current_finite_mass_representation R h2 m m (U m) (hU m) Q0 hQM.
have [K hQK] := hQF.
pose hQF0 := (ex_intro _ K hQK : Flat m m Q0).
pose Qw := Weigh m m Q0 hQ beta hBeta.
pose Qc := Weigh m m Q0 hQ (fun x=>alpha (Psi x)) hComp.
pose hRK := @slice_transverse_weight_flat R h2 m m (U m) (hU m) Q0 hQ beta hBeta K hQK.
pose hR := (ex_intro _ K hRK : Flat m m Qw).
pose hCK := @slice_transverse_weight_flat R h2 m m (U m) (hU m) Q0 hQ (fun x=>alpha (Psi x)) hComp K hQK.
pose hCF := (ex_intro _ K hCK : Flat m m Qc).
have eQw : Qw=Qc.
  apply: (@slice_transverse_weight_agrees_on_support R h2 m m (U m) (hU m) Q0 hQ _ _ hBeta hComp).
  by move=> x hx; exact: (@hCoeffs x (@hQS x hx)).
pose P := Fwd m N Psi hPsi m Q0 hQF0.
have eP : P=S.
  apply: (etrans _ eS).
  exact: (@current_flat_lipschitz_pushforward_proof_independent R h2 m N m (U m) (U N) (hU m) (hU N)
    Psi (fun _ _=>Logic.I) hPsi Q0 hQF0 (hFwd N m Phi hPhi m S hS)).
pose hSRep := @current_finite_mass_representation R h2 N m (U N) (hU N) S
  (@normal_current_is_flat_finite_mass R h2 N m (U N) (hU N) S hSN).2.
pose hP : Rep N m P := eq_ind_r (Rep N m) hSRep eP.
have ePush := @slice_transverse_weight_image R h2 m N m (U m) (U N) (hU m) (hU N)
  Psi (fun _ _=>Logic.I) hPsi hClass K Q0 hQ hQK alpha hAlpha hComp hP.
have hAgree (p : Dt N m) : st N m p `<=` O -> cv N m S p=cv N m T p.
  move=> hp; rewrite current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau R h2 N m (U N) (hU N) O (inc gamma) hOne p hp).
have eWeight : Weigh N m P hP alpha hAlpha=Weigh N m T hT alpha hAlpha.
  have hEq (u:C N m) (hu:Rep N m u) : u=S ->
    Weigh N m u hu alpha hAlpha=Weigh N m T hT alpha hAlpha.
    move=> e; subst u.
    exact: (@slice_transverse_weight_locality R h2 N m (U N) O (hU N) hOInt
      (fun _ _=>Logic.I) alpha hAlpha hOff S T hu hT hAgree).
  exact: (@hEq P hP eP).
exists hS,hQ,hR; split=> //; split=> //; split=> //; split=> //; split=> //.
have eR := @current_flat_lipschitz_pushforward_congruence R h2 m N m (U m) (U N)
  (hU m) (hU N) Psi (fun _ _=>Logic.I) hPsi Qw Qc hR hCF eQw.
exact: (etrans eR (etrans ePush eWeight)).
Qed.
End WeightInChart.
