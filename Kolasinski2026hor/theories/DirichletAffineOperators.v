(** MK2, Lemma 6.11, p. 18. The signed operators on
    Sobolev classes have one affine coefficient path. Their
    right-hand sides remain the corresponding actual densities. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  SymmetricForms EllipticSystemForms EllipticSymbolOperator ModuleQuotient SubspaceCarrier
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import Ellipticity CoefficientPath.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace DirichletLoadOperator
  DirichletDensityPath DirichletDensityOperator DirichletPathRepresentatives.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletAffineOperators.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W0 := (@mk2_6_11_sobolev_hessian R m k).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass hVol).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R V S).
Local Notation ws := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp hMass hVol).
Local Notation hws := (@mk2_6_11_sobolev_representative_norm_laws R m k U hU p mass hp hMass hVol).
Local Notation ker := (@gt_7_5_seminorm_kernel R W ws hws).
Local Notation K := (@mk2_6_11_sobolev_space R m k U hU p mass hp hMass hVol).
Local Notation Q := (@mk2_6_11_load_space R E k mu p hm (ltW hp)).
Local Notation proj := (@quotient_projection R W ker).
Local Notation c a i j l b := (@elliptic_coefficient R m k a i j l b).
Local Notation lc f hf := (@mk2_6_11_load_class R E k mu p hm (ltW hp) f hf).
Variable a : X -> A.
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation At t := (@mk2_6_11_path_coefficient R m k a t).
Local Notation Dt t := (fun i j l b x => t*:DA i j l b x).
Local Notation bDelta := (fun x => a x-b0).
Local Notation rho a C := (@mk2_6_11_sobolev_density_hom R m k a C).

Hypothesis hProduct : forall i j l b (f g : X -> R),
  L f -> L g -> Weak i f g ->
  let value := (fun x => c (bDelta x) i j l b*f x) in
  let deriv := (fun x => c (bDelta x) i j l b*g x+DA i j l b x (e i)*f x) in
  L value /\ L deriv /\ Weak i value deriv.

Local Notation op B hB hL := (@mk2_6_11_dirichlet_load_operator R m k U hU p mass hp hMass hVol B hB hL).
Local Notation local a C := (@mk2_6_11_sobolev_density_local R m k a C).
Local Notation bL := (fun _ : X => b0).
Local Notation dL := (fun _ _ _ _ _ => (0 : Hom X R^o)).
Local Notation hL := (@mk2_6_11_laplace_load_representative R m k U hU hUM p mass hp hMass hVol a DA hProduct).
Local Notation hD := (@mk2_6_11_perturbed_load_representative R m k U hU p mass hp hMass hVol a DA hProduct).
Local Notation ht t := (fun v hv => (@mk2_6_11_path_load_representative R m k U hU hUM p mass hp hMass hVol a DA hProduct t v hv).1).

Definition mk2_6_11_laplace_operator : Hom K Q := op (rho bL dL) hL (local bL dL).
Definition mk2_6_11_coefficient_difference_operator : Hom K Q := op (rho bDelta DA) hD (local bDelta DA).
Definition mk2_6_11_path_operator t : Hom K Q := op (rho (At t) (Dt t)) (ht t) (local (At t) (Dt t)).

Lemma mk2_6_11_laplace_operatorE z :
  mk2_6_11_laplace_operator z=lc (rho bL dL (value (repr z)))
    (@mk2_6_11_laplace_load_representative R m k U hU hUM p mass hp hMass hVol a DA hProduct
      (value (repr z)) (subspace_valP (repr z))).
Proof.
have h := @mk2_6_11_dirichlet_load_operatorE R m k U hU p mass hp hMass hVol (rho bL dL) hL (local bL dL) (repr z).
rewrite quotient_projection_surjective in h.
rewrite /mk2_6_11_laplace_operator h.
exact: (@mk2_6_11_load_on_representativesE R m k U hU p mass hp hMass hVol (rho bL dL) hL (repr z)).
Qed.

Lemma mk2_6_11_path_operatorE t z :
  mk2_6_11_path_operator t z=lc (rho (At t) (Dt t) (value (repr z)))
    (@mk2_6_11_path_load_representative R m k U hU hUM p mass hp hMass hVol a DA hProduct
      t (value (repr z)) (subspace_valP (repr z))).1.
Proof.
have h := @mk2_6_11_dirichlet_load_operatorE R m k U hU p mass hp hMass hVol (rho (At t) (Dt t)) (ht t) (local (At t) (Dt t)) (repr z).
rewrite quotient_projection_surjective in h.
rewrite /mk2_6_11_path_operator h.
exact: (@mk2_6_11_load_on_representativesE R m k U hU p mass hp hMass hVol (rho (At t) (Dt t)) (ht t) (repr z)).
Qed.

Theorem mk2_6_11_path_operator_affine t :
  mk2_6_11_path_operator t = mk2_6_11_laplace_operator+t*:mk2_6_11_coefficient_difference_operator.
Proof.
apply: hom_ext=> z.
have <- := @quotient_projection_surjective R W ker z.
rewrite /mk2_6_11_path_operator /mk2_6_11_laplace_operator /mk2_6_11_coefficient_difference_operator
  hom_addE hom_scaleE !mk2_6_11_dirichlet_load_operatorE.
rewrite (@mk2_6_11_load_on_representativesE R m k U hU p mass hp hMass hVol (rho (At t) (Dt t)) (ht t) (repr z)).
rewrite (@mk2_6_11_load_on_representativesE R m k U hU p mass hp hMass hVol (rho bL dL) hL (repr z)).
rewrite (@mk2_6_11_load_on_representativesE R m k U hU p mass hp hMass hVol (rho bDelta DA) hD (repr z)).
pose v := value (repr z).
pose f := rho bL dL v.
pose g := rho bDelta DA v.
pose h := rho (At t) (Dt t) v.
suff affine (hf : @mk2_6_11_load_coordinates R E k mu p f)
    (hg : @mk2_6_11_load_coordinates R E k mu p g) (hh : @mk2_6_11_load_coordinates R E k mu p h) :
  lc h hh=lc f hf+t*:lc g hg.
  exact: affine.
have hSum : @mk2_6_11_load_coordinates R E k mu p (t*:g+f).
  apply: (@mk2_6_11_load_coordinates_add R E k mu p hm); last exact: hf.
  exact: (@mk2_6_11_load_coordinates_scale R E k mu p hm t g hg).
rewrite [RHS]addrC.
rewrite -(@mk2_6_11_load_class_affine R E k mu p hm (ltW hp) t g f hg hf hSum).
apply: (@mk2_6_11_load_class_eq R E k mu p hm (ltW hp) h _ hh hSum).2.
apply: (@measure_almost_everywhere_mono R E mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
change (h x=t*:g x+f x).
rewrite addrC.
exact: (@mk2_6_11_signed_density_path_affine R m k a (G v) (W0 v) DA t x).
Qed.
End DirichletAffineOperators.
