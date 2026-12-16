(** MK2, Miniremark 9.11, p. 47: whenever 0 < ρ < ∞, the restriction
    of the Lipschitzian map g to the open ball U(0, ρ) belongs to
    W^{1,1}(U(0, ρ), R^{n-d}).

    The weak gradient is the one of Lemma 7.6
    ([mk2_7_6_lipschitz_boundary_gradient]), which places g in
    W^{1,2}(U(0, ρ)); since the ball has finite Lebesgue measure,
    Giusti (2003), section 3.4, p. 95, gives the exponent 1.

    Representation. Membership is [mk2_6_2_vector_w1p] with p = 1 on the
    open ball with centre 0, as in Definition 6.2; it keeps a weak
    gradient representative. The Lipschitz condition is stated with the
    Euclidean norms, and m = n.+1 makes the dimension of the domain
    positive. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP
  EuclideanLebesgueDimensions EuclideanBallVolume MeasureUP MeasureRestriction
  SubspaceCarrier TotalScalarLpUP EuclideanHomInnerCharts.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Giusti2003 Require Import SquareIntegrablePairing SobolevFiniteMassEmbedding.
From MK2 Require Import VectorSobolevTrace DirichletGradientFields LipschitzBoundaryGradient
  DirichletVectorTrace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzBallSobolev.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation leb := (@euclidean_lebesgue_is_measure R m).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation hm r := (measure_restrict_is_measure leb (U r)).
Local Notation coord := (@coordinate_basis R m).
Local Notation Hf := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S r := (@giusti_ltwo_subspace R T (mu r) (hm r)).
Local Notation valF r := (@subspace_val R Hf (S r)).
Local Notation Grad r := (@mk2_7_6_gradient_field R m k T (mu r) (hm r)).

Theorem mk2_9_11_lipschitz_ball_sobolev (g : X -> Y) (lambda rho : R) :
  0 < rho -> 0 <= lambda -> (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
  exists (Dg : X -> H), @mk2_6_2_vector_w1p R m k (U rho) (hU rho) 1 g Dg.
Proof.
move=> hr hl hLip.
have hMeas := @gt_ball_lebesgue_measurable R m (0:T) rho.
pose mass := @euclidean_unit_ball_volume R m * rho^+m.
have hm0 : 0 <= mass :=
  mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hmE : mu rho setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U rho = [set z : T | `|z-(0:T)| < rho].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have [Dg [hGL [hGweak _]]] :=
  @mk2_7_6_lipschitz_boundary_gradient R m k (0:T) rho g lambda (ltn0Sn n) hr hl hLip.
pose Fg := Grad rho Dg.
have eGrad (ij : [the finType of ('I_m * 'I_k)%type]) :
    (fun x => Fg x (coord ij.1) ij.2)=valF rho (Dg ij).
  case: ij=> i j; apply: funext=> x.
  exact: (@mk2_7_6_gradient_field_entry R m k T (mu rho) (hm rho) Dg x i j).
have h12 : @mk2_6_2_vector_w1p R m k (U rho) (hU rho) 2 g Fg.
  apply: (@mk2_7_6_vector_sobolev_of_coordinates R m k (U rho) (hU rho) hMeas g Fg hGL)=> ij.
  rewrite eGrad; split; first exact: (@subspace_valP R Hf (S rho) (Dg ij)).
  exact: hGweak.
have [hmg [hmF [hlg [hlF hweak]]]] := h12.
have one_two : (1:R) < 2 by rewrite ltr1n.
exists Fg; split; first exact: hmg.
split; first exact: hmF.
split; first exact: (@giusti_3_4_finite_mass_lp_inclusion R T (mu rho) (hm rho) _
  mass 1 2 hm0 hmE (lexx 1) one_two hlg).1.
split; first exact: (@giusti_3_4_finite_mass_lp_inclusion R T (mu rho) (hm rho) _
  mass 1 2 hm0 hmE (lexx 1) one_two hlF).1.
exact: hweak.
Qed.

End LipschitzBallSobolev.
