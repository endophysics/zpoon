# Invoked only by scripts/build-historical-eras-adapters.sh from a configured SDK.
# Upstream remains the authority for compiler flags and link order.
include Makefile

ifndef ERA_ADAPTER_SOURCES
$(error ERA_ADAPTER_SOURCES is required)
endif
ifndef ERA_ADAPTER_OUTPUT
$(error ERA_ADAPTER_OUTPUT is required)
endif

.PHONY: historical-era-adapter
historical-era-adapter: $(ERA_ADAPTER_SOURCES)
	$(MKDIR_P) $(dir $(ERA_ADAPTER_OUTPUT))
	$(LIBTOOL) --tag=CXX --mode=link $(CXX) $(DEFS) $(DEFAULT_INCLUDES) $(INCLUDES) $(AM_CPPFLAGS) $(BITCOIN_CONFIG_INCLUDES) $(BITCOIN_INCLUDES) $(CPPFLAGS) $(ERA_ADAPTER_INCLUDE_FLAGS) $(CXXFLAGS) $(AM_CXXFLAGS) $(PIE_FLAGS) $(ERA_ADAPTER_SOURCES) -o $(ERA_ADAPTER_OUTPUT) $(LDFLAGS) $(zcashd_LDFLAGS) $(zcashd_LDADD) $(LIBS)
