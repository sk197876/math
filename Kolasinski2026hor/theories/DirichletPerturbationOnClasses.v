(** MK2, Lemma 6.11, p. 18, (3). Apply the coordinate
    perturbation estimate to the actual right-hand sides in
    the two load classes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates Hom
  SymmetricForms SymmetricOperatorNorm SubspaceCarrier MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevGradientLength.
From MK2 Require Import Ellipticity CoefficientPath WeakEllipticFlux WeakFluxDivergence DirichletPerturbationEstimate.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace DirichletJetNorms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletPerturbationOnClasses.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation J1 := [the finType of ('I_m * 'I_k)%type].
Local Notation J2 := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W0 := (@mk2_6_11_sobolev_hessian R m k).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass hVol).
Local Notation W := (subspace_space S).
Local Notation v z := (@subspace_val R V S (repr z)).
Local Notation K := (@mk2_6_11_sobolev_space R m k U hU p mass hp hMass hVol).
Local Notation lc f hf := (@mk2_6_11_load_class R E k mu p hm (ltW hp) f hf).
Local Notation P := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation Q := (@mk2_6_11_load_space R E k mu p hm (ltW hp)).
Local Notation NQ := (@mk2_6_11_load_norm R E k mu p hm (ltW hp)).
Local Notation Z1 := (@mk2_6_11_gradient_coordinate_norm R m k U hU p mass hp hMass hVol).
Local Notation Z2 := (@mk2_6_11_hessian_coordinate_norm R m k U hU p mass hp hMass hVol).
Local Notation dim := ((k * m * m * k)%:R : R).
Variable a : X -> A.
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation At t := (@mk2_6_11_path_coefficient R m k a t).
Local Notation dt t := (fun i j l b x => t*:DA i j l b x).
Local Notation rho a C z := (@mk2_6_11_weak_flux_density R m k
  (@mk2_6_11_weak_flux_partial R m k a (G (v z)) (W0 (v z)) C)).
Local Notation f0 z := (rho (fun _ => b0) (fun _ _ _ _ _ => 0) z).
Local Notation ft t z := (rho (At t) (dt t) z).

Theorem mk2_6_11_perturbation_of_sobolev_load_classes (t eps Lam : R) (z : K)
    (h0 : P (f0 z)) (ht0 : P (ft t z)) :
  0 <= t <= 1 -> 0 <= eps -> 0 <= Lam ->
  measure_almost_everywhere mu [set x : E | (op (a x-b0)%R <= eps%:E)%E] ->
  (forall i j l b x, `|DA i j l b x (e i)| <= Lam) ->
  NQ (lc (f0 z) h0-lc (ft t z) ht0) <= dim*(eps*Z2 z+Lam*Z1 z).
Proof.
move=> ht he hLam hAE hDA.
pose f := f0 z.
pose g := ft t z.
have hSum : P ((-1)*:g+f).
  apply: (@mk2_6_11_load_coordinates_add R E k mu p hm); last exact: h0.
  exact: (@mk2_6_11_load_coordinates_scale R E k mu p hm (-1) g ht0).
have eSum : lc ((-1)*:g+f) hSum=lc f h0-lc g ht0.
  by rewrite (@mk2_6_11_load_class_affine R E k mu p hm (ltW hp) (-1) g f ht0 h0 hSum) scaleN1r addrC.
rewrite -eSum mk2_6_11_load_normE.
have eDiff : ((-1)*:g+f : F)=f-g by rewrite scaleN1r addrC.
rewrite eDiff.
have hLen : L (fun x => NY ((f-g) x)).
  rewrite -eDiff.
  exact: (@gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp) _ hSum).
pose g1 x := \sum_(j : J1) `|v z (inr (inl j)) x|.
pose w2 x := \sum_(j : J2) `|v z (inr (inr j)) x|.
have [hG [hW [hNG hNW]]] := @mk2_6_11_sobolev_coordinate_majorants R m k U hU p mass hp hMass hVol z.
have hG0 x : 0 <= g1 x by rewrite /g1 sumr_ge0 // => j _; exact: normr_ge0.
have hW0 x : 0 <= w2 x by rewrite /w2 sumr_ge0 // => j _; exact: normr_ge0.
have hBoth : measure_almost_everywhere mu [set x : E |
    (op (a x-b0)%R <= eps%:E)%E /\
    (forall i j l b, `|dt t i j l b x (e i)| <= Lam) /\
    (forall l b, `|G (v z) x (e l) b| <= g1 x) /\
    (forall i l b, `|W0 (v z) i l b x| <= w2 x)].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  split=> //; split.
  - move=> i j l b.
    rewrite hom_scaleE.
    change (`|t*DA i j l b x (e i)| <= Lam).
    rewrite normrM (ger0_norm (andP ht).1).
    apply: le_trans (ler_wpM2l (andP ht).1 (hDA i j l b x)) _.
    by rewrite -[Lam in leRHS]mul1r; apply: ler_wpM2r => //; exact: (andP ht).2.
  split.
  - move=> l b; rewrite mk2_6_11_sobolev_gradient_entry /g1 (bigD1 (l,b)) //= lerDl.
    by apply: sumr_ge0=> i _; exact: normr_ge0.
  move=> i l b; rewrite /W0 /w2 (bigD1 (i,l,b)) //= lerDl.
  by apply: sumr_ge0=> j _; exact: normr_ge0.
have h := @mk2_6_11_path_perturbation_estimate R m k a (G (v z)) (W0 (v z)) (dt t) t mu hm p
  eps Lam w2 g1 ht he hLam hW hG hW0 hG0 hLen.2.1 hBoth.
apply: le_trans h.2 _.
exact: (@ler_wpM2l R dim (ler0n R (k * m * m * k)%N) _ _ (lerD (ler_wpM2l he hNW) (ler_wpM2l hLam hNG))).
Qed.
End DirichletPerturbationOnClasses.
