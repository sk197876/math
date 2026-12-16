(** OpenAI (2026), §2, blueprint lt:new-codazzi.
    The normal component of the derivative of the extended second
    fundamental form is symmetric on the tangent space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator FiniteCoordinates TangentConeUP
  NormalConeUP NormFiniteLinearBound PartialFunctionUP NormClassOneUP NormRegularityFiniteSum
  NormRegularityOperations EuclideanSubmanifoldUP CriticalManifoldClassLaws
  CriticalRelativeDifferentialLaws RelativeClassUP HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature
  AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import HeightNearestSecondOperator HeightCurvatureSecondForm
  HeightProjectorPairings HeightCurvatureBound.
From OpenAI2026aer Require Import TangentRegularity OperatorCalculus.
From Federer Require Import GrassmannSubspaces GrassmannHomogeneousSpace.

From Federer Require Import NormDifferentialLocal NormDifferentialDirectional.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TangentTensor TensorDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Codazzi.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Variable S : set E.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation isForm y b := (@is_local_second_fundamental_form R n S y b).
Local Notation opH := (@aer_endomorphism_norm R n).
Local Notation opJ := (@mk2_height_second_operator_normP R n).

Local Notation fixH := (@aer_fixed_differential R E E N N GN GN ON GO opH E N GN).
Local Notation fixJ := (@aer_fixed_differential R E H N ON GN GO OJ GJ opJ E N GN).
Variable Xi : E -> J.
Variable y : E.
Local Notation T := (tau y).
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi) (sy : S y).
Local Notation surface := (@critical_submanifold_lower_class R n m 3 2 S isT high).
Variables (U : set E) (G : E -> J) (L : Hom E J).
Hypotheses (extends : forall x, S x -> U x -> Xi x = G x)
  (differential : has_norm_differential N OJ U G y L).

(** Source for [aer_tensor_second_expansion]: blueprint
    lt:new-projection-field, item:lt:pf:h, and lt:new-codazzi.
    Use an extension of the tangent projector of class two. The
    differential of G is evaluated only on tangent vectors. *)
Theorem aer_tensor_second_expansion :
  exists (W : set E) (P : E -> H) (D : J) (Q : Hom E J),
    [ /\ forall x, S x -> W x -> P x = tau x,
      has_norm_differential N ON W P y D,
      forall u v, Q u v = Q v u &
      forall u, Tan y u -> forall v w, L u v w =
        (Q u (T v) + D (D u v)) (T w) + D (T v) (D u w) ].
Proof.
have [W [P [wy [cp agree]]]] := @aer_tangent_projector_class R n m 1 S high y sy.
have ext x sx wx := esym (agree x sx wx).2.
have [D [cd dp]] := @aer_derivative_field R E H N ON GN GO OJ GJ opJ W P 1 cp.
have [dP step] := (@norm_class_firstP R E J N OJ GN GJ W D).1 cd.
pose Q := dP y.
have dq : has_norm_differential N OJ W D y Q := norm_class_one_differential step wy.
have sym := @aer_second_symmetric R E H N ON GN GO OJ opJ W P D y Q dp dq.
pose F := fun x => aer_tensor_extension (P x) (D x).
have cf := aer_tensor_extension_class (norm_class_lower (leqnSn 1) cp) cd.
have [dF first] := (@norm_class_firstP R E J N OJ GN GJ W F).1 cf.
have df := norm_class_one_differential first wy.
have ab x : S x -> W x -> Xi x = F x.
  move=> sx wx.
  have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S x surface sx.
  apply: hom_ext=> u; apply: hom_ext=> v.
  rewrite (@tensor x sx b form) /F (ext x sx wx).
  exact: esym (@aer_tensor_extension_value R n m S surface W P x (D x) b sx ext
    (dp x wx) form u v).
exists W,P,(D y),Q; split=> //.
- exact (dp y wy).
move=> u tu v w.
have same := @aer_relative_derivatives_agree R n S J OJ GJ Xi U W G F y L (dF y)
  sy extends ab differential df u tu.
rewrite same.
have rule := @aer_tensor_derivative_rule R n W P D y Q (dF y) (dp y wy) dq df u v w.
by rewrite (ext y sy wy) in rule.
Qed.
(** Source for [aer_codazzi]: blueprint lt:new-codazzi.
    The second differential of the extended projector is
    symmetric. The first differential on two tangent vectors
    is the second fundamental form. The term in which the first
    differential acts on a normal vector is tangent. *)
Theorem aer_codazzi u v w z :
  Tan y u -> Tan y v -> Tan y w -> Nor y z ->
  B (L u v w) z = B (L v u w) z.
Proof.
move=> tu tv tw nz.
have [W [P [D [Q [ext dp sym rule]]]]] := aer_tensor_second_expansion.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [bs _ normal _] := form.
have [value pair] := @km_3_1_projector_differential_pairings R n m S W P y D b
  surface sy ext dp form.
have fixed a := @height_projector_fixed R n m S y a surface sy.
have hz := @mk2_height_normal_in_projector_kernel R n m S y z surface sy nz.
have [_ _ vanish] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
have mixed a c : Tan y a -> Tan y c -> B (D a (D c w)) z = 0.
  move=> ta tc.
  have nor : Nor y (D c w).
    move=> t tt; rewrite -(value w c tw tc) (inner_symmetric hB) (normal w c t tw tc tt).
    exact: lexx.
  have kill := @mk2_height_normal_in_projector_kernel R n m S y (D c w) surface sy nor.
  have eqn := pair a (D c w) z.
  rewrite -!(@tensor y sy b form) (vanish _ _ kill) (vanish _ _ hz)
    (fixed _ ta) ![B 0 _](bil0l (inner_bilinear hB)) add0r in eqn.
  exact eqn.
have same : D u v = D v u by rewrite -(value v u tv tu) -(value u v tu tv) (bs _ _ tv tu).
rewrite (rule _ tu) (rule _ tv) (fixed _ tu) (fixed _ tv) (sym u v) same.
by rewrite !(bilDl (inner_bilinear hB)) (mixed v u tv tu) (mixed u v tu tv).
Qed.
(** Source for [aer_tensor_derivative_symmetric]: blueprint
    lt:new-projection-field, item:lt:pf:h. Interchanging the
    arguments gives another extension of the same field on S. *)
Lemma aer_tensor_derivative_symmetric u v w :
  Tan y u -> L u v w = L u w v.
Proof.
move=> tu.
have [V [dv ev]] := @fixJ U G y L v differential.
have [A [da ea]] := @fixH U _ y V w dv.
have [W [dw ew]] := @fixJ U G y L w differential.
have [C [dc ec]] := @fixH U _ y W v dw.
have same := @aer_relative_derivatives_agree R n S E N GN (fun x => Xi x v w)
  U U _ _ y A C sy _ _ da dc u tu.
rewrite (ea u) (ec u) ev ew in same.
apply: same.
- by move=> x sx ux; rewrite (@extends x sx ux).
move=> x sx ux.
have [sym _ _] := @aer_tensor_algebra R n m S surface Xi tensor x sx.
by rewrite sym (@extends x sx ux).
Qed.

(** Source for [aer_tensor_derivative_normal]: blueprint
    lt:new-projection-field, item:lt:pf:h. The derivative of the
    projector along the submanifold takes normal vectors to tangent
    vectors. The extension used for it can be chosen independently
    of the extension used for the tensor. *)
Theorem aer_tensor_derivative_normal (W : set E) (P : E -> H) (D : J) u v w :
  (forall x, S x -> W x -> P x = tau x) ->
  has_norm_differential N ON W P y D -> Tan y u -> Nor y w ->
  L u v w = Xi y v (D u w).
Proof.
move=> ext dp tu nw.
have [W' [P' [D' [Q [ext' dp' _ rule]]]]] := aer_tensor_second_expansion.
have same := @aer_relative_derivatives_agree R n S H ON GO tau W W' P P' y D D'
  sy (fun x sx wx => esym (ext x sx wx)) (fun x sx wx => esym (ext' x sx wx))
  dp dp' u tu.
have hw := @mk2_height_normal_in_projector_kernel R n m S y w surface sy nw.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [value pair] := @km_3_1_projector_differential_pairings R n m S W' P' y D' b
  surface sy ext' dp' form.
have app := @tensor y sy b form.
have [_ _ vanish] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
have fixed a := @height_projector_fixed R n m S y a surface sy.
have range a := @aer_tangent_range R n m S surface y a sy.
have du z : B (D' u w) z = B (Xi y u z) w.
  have eqn := pair u w z.
  by rewrite -!app (vanish _ _ hw) (fixed _ tu) (bil0l (inner_bilinear hB)) add0r in eqn.
have tang : T (D' u w) = D' u w.
  apply/eqP; rewrite -subr_eq0 -(inner_self_eq0 hB).
  rewrite (bilBl (inner_bilinear hB)) (@mk2_4_2_tangent_projector_self_adjoint R n m S y surface sy).
  rewrite !du !app (fixed _ (range _)).
  by rewrite subrr eqxx.
rewrite (rule _ tu) hw (lin0 (hom_linear _)) add0r same app.
have val := @aer_tensor_extension_value R n m S surface W' P' y D' b sy ext' dp' form v (D' u w).
by rewrite -val aer_tensor_extensionE tang.
Qed.
End Codazzi.
