import Lake
open Lake DSL

package pin19 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib PIN19 where
  roots := #[`PIN19]
